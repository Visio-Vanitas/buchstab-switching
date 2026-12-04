import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PCT8L_S0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

namespace BuchstabSwitchingK2.FiniteSlabs
namespace PCT8L

/-- The tilted packed support-count states at the checkpoints dominate `rosserSupportCount`. -/
theorem ok_0 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 0 P_0 :=
  PackedCount.packedCountOK_init (by decide) (by decide) (by decide) init_ok
theorem ok_98 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 98 P_98 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_98 ok_0
theorem ok_99 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 99 P_99 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_99 ok_98
theorem ok_102 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 102 P_102 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_102 ok_99
theorem ok_103 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 103 P_103 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_103 ok_102
theorem ok_104 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 104 P_104 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_104 ok_103
theorem ok_105 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 105 P_105 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_105 ok_104
theorem ok_106 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 106 P_106 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_106 ok_105
theorem ok_107 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 107 P_107 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_107 ok_106
theorem ok_108 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 108 P_108 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_108 ok_107
theorem ok_109 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 109 P_109 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_109 ok_108
theorem ok_110 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 110 P_110 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_110 ok_109
theorem ok_111 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 111 P_111 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_111 ok_110
theorem ok_112 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 112 P_112 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_112 ok_111
theorem ok_113 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 113 P_113 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_113 ok_112
theorem ok_114 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 114 P_114 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_114 ok_113
theorem ok_115 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 115 P_115 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_115 ok_114
theorem ok_116 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 116 P_116 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_116 ok_115
theorem ok_117 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 117 P_117 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_117 ok_116
theorem ok_118 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 118 P_118 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_118 ok_117
theorem ok_119 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 119 P_119 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_119 ok_118
theorem ok_120 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 120 P_120 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_120 ok_119
theorem ok_121 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 121 P_121 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_121 ok_120
theorem ok_122 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 122 P_122 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_122 ok_121
theorem ok_123 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 123 P_123 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_123 ok_122
theorem ok_124 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 124 P_124 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_124 ok_123
theorem ok_125 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 125 P_125 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_125 ok_124
theorem ok_126 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 126 P_126 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_126 ok_125
theorem ok_127 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 127 P_127 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_127 ok_126
theorem ok_128 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 128 P_128 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_128 ok_127
theorem ok_129 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 129 P_129 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_129 ok_128
theorem ok_130 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 130 P_130 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_130 ok_129
theorem ok_131 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 131 P_131 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_131 ok_130
theorem ok_132 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 132 P_132 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_132 ok_131
theorem ok_133 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 133 P_133 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_133 ok_132
theorem ok_134 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 134 P_134 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_134 ok_133
theorem ok_135 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 135 P_135 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_135 ok_134
theorem ok_136 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 136 P_136 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_136 ok_135
theorem ok_137 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 137 P_137 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_137 ok_136
theorem ok_138 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 138 P_138 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_138 ok_137
theorem ok_139 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 139 P_139 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_139 ok_138
theorem ok_140 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 140 P_140 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_140 ok_139
theorem ok_141 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 141 P_141 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_141 ok_140
theorem ok_142 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 142 P_142 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_142 ok_141
theorem ok_143 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 143 P_143 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_143 ok_142
theorem ok_144 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 144 P_144 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_144 ok_143
theorem ok_145 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 145 P_145 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_145 ok_144
theorem ok_146 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 146 P_146 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_146 ok_145
theorem ok_147 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 147 P_147 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_147 ok_146
theorem ok_148 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 148 P_148 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_148 ok_147
theorem ok_149 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 149 P_149 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_149 ok_148
theorem ok_150 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 150 P_150 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_150 ok_149
theorem ok_151 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 151 P_151 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_151 ok_150
theorem ok_152 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 152 P_152 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_152 ok_151
theorem ok_153 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 153 P_153 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_153 ok_152
theorem ok_154 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 154 P_154 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_154 ok_153
theorem ok_155 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 155 P_155 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_155 ok_154
theorem ok_156 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 156 P_156 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_156 ok_155
theorem ok_157 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 157 P_157 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_157 ok_156
theorem ok_158 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 158 P_158 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_158 ok_157
theorem ok_159 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 159 P_159 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_159 ok_158
theorem ok_160 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 160 P_160 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_160 ok_159
theorem ok_161 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 161 P_161 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_161 ok_160
theorem ok_162 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 162 P_162 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_162 ok_161
theorem ok_163 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 163 P_163 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_163 ok_162
theorem ok_164 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 164 P_164 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_164 ok_163
theorem ok_165 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 165 P_165 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_165 ok_164
theorem ok_166 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 166 P_166 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_166 ok_165
theorem ok_167 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 167 P_167 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_167 ok_166
theorem ok_168 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 168 P_168 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_168 ok_167
theorem ok_169 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 169 P_169 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_169 ok_168
theorem ok_170 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 170 P_170 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_170 ok_169
theorem ok_171 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 171 P_171 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_171 ok_170
theorem ok_172 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 172 P_172 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_172 ok_171
theorem ok_173 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 173 P_173 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_173 ok_172
theorem ok_174 : PackedCount.PackedCountOK (bins18For 8) 288 983 0 160 1 1 8 174 P_174 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_174 ok_173

end PCT8L
end BuchstabSwitchingK2.FiniteSlabs
