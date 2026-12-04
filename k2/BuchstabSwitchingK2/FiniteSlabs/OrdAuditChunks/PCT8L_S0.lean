import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PCT8L_Bins
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PCT8L_D0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PCT8L_D1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PCT8L_D2
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PCT8L_D3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

namespace BuchstabSwitchingK2.FiniteSlabs
namespace PCT8L

theorem init_ok : PackedCount.initOK 288 983 0 160 1 1 P_0 = true := by
  decide +kernel
theorem run_98 : PackedCount.runC 288 983 0 160 (0 + 1) ((bins.drop 0).take (98 - 0)) P_0 = some P_98 := by
  decide +kernel
theorem run_99 : PackedCount.runC 288 983 0 160 (98 + 1) ((bins.drop 98).take (99 - 98)) P_98 = some P_99 := by
  decide +kernel
theorem run_102 : PackedCount.runC 288 983 0 160 (99 + 1) ((bins.drop 99).take (102 - 99)) P_99 = some P_102 := by
  decide +kernel
theorem run_103 : PackedCount.runC 288 983 0 160 (102 + 1) ((bins.drop 102).take (103 - 102)) P_102 = some P_103 := by
  decide +kernel
theorem run_104 : PackedCount.runC 288 983 0 160 (103 + 1) ((bins.drop 103).take (104 - 103)) P_103 = some P_104 := by
  decide +kernel
theorem run_105 : PackedCount.runC 288 983 0 160 (104 + 1) ((bins.drop 104).take (105 - 104)) P_104 = some P_105 := by
  decide +kernel
theorem run_106 : PackedCount.runC 288 983 0 160 (105 + 1) ((bins.drop 105).take (106 - 105)) P_105 = some P_106 := by
  decide +kernel
theorem run_107 : PackedCount.runC 288 983 0 160 (106 + 1) ((bins.drop 106).take (107 - 106)) P_106 = some P_107 := by
  decide +kernel
theorem run_108 : PackedCount.runC 288 983 0 160 (107 + 1) ((bins.drop 107).take (108 - 107)) P_107 = some P_108 := by
  decide +kernel
theorem run_109 : PackedCount.runC 288 983 0 160 (108 + 1) ((bins.drop 108).take (109 - 108)) P_108 = some P_109 := by
  decide +kernel
theorem run_110 : PackedCount.runC 288 983 0 160 (109 + 1) ((bins.drop 109).take (110 - 109)) P_109 = some P_110 := by
  decide +kernel
theorem run_111 : PackedCount.runC 288 983 0 160 (110 + 1) ((bins.drop 110).take (111 - 110)) P_110 = some P_111 := by
  decide +kernel
theorem run_112 : PackedCount.runC 288 983 0 160 (111 + 1) ((bins.drop 111).take (112 - 111)) P_111 = some P_112 := by
  decide +kernel
theorem run_113 : PackedCount.runC 288 983 0 160 (112 + 1) ((bins.drop 112).take (113 - 112)) P_112 = some P_113 := by
  decide +kernel
theorem run_114 : PackedCount.runC 288 983 0 160 (113 + 1) ((bins.drop 113).take (114 - 113)) P_113 = some P_114 := by
  decide +kernel
theorem run_115 : PackedCount.runC 288 983 0 160 (114 + 1) ((bins.drop 114).take (115 - 114)) P_114 = some P_115 := by
  decide +kernel
theorem run_116 : PackedCount.runC 288 983 0 160 (115 + 1) ((bins.drop 115).take (116 - 115)) P_115 = some P_116 := by
  decide +kernel
theorem run_117 : PackedCount.runC 288 983 0 160 (116 + 1) ((bins.drop 116).take (117 - 116)) P_116 = some P_117 := by
  decide +kernel
theorem run_118 : PackedCount.runC 288 983 0 160 (117 + 1) ((bins.drop 117).take (118 - 117)) P_117 = some P_118 := by
  decide +kernel
theorem run_119 : PackedCount.runC 288 983 0 160 (118 + 1) ((bins.drop 118).take (119 - 118)) P_118 = some P_119 := by
  decide +kernel
theorem run_120 : PackedCount.runC 288 983 0 160 (119 + 1) ((bins.drop 119).take (120 - 119)) P_119 = some P_120 := by
  decide +kernel
theorem run_121 : PackedCount.runC 288 983 0 160 (120 + 1) ((bins.drop 120).take (121 - 120)) P_120 = some P_121 := by
  decide +kernel
theorem run_122 : PackedCount.runC 288 983 0 160 (121 + 1) ((bins.drop 121).take (122 - 121)) P_121 = some P_122 := by
  decide +kernel
theorem run_123 : PackedCount.runC 288 983 0 160 (122 + 1) ((bins.drop 122).take (123 - 122)) P_122 = some P_123 := by
  decide +kernel
theorem run_124 : PackedCount.runC 288 983 0 160 (123 + 1) ((bins.drop 123).take (124 - 123)) P_123 = some P_124 := by
  decide +kernel
theorem run_125 : PackedCount.runC 288 983 0 160 (124 + 1) ((bins.drop 124).take (125 - 124)) P_124 = some P_125 := by
  decide +kernel
theorem run_126 : PackedCount.runC 288 983 0 160 (125 + 1) ((bins.drop 125).take (126 - 125)) P_125 = some P_126 := by
  decide +kernel
theorem run_127 : PackedCount.runC 288 983 0 160 (126 + 1) ((bins.drop 126).take (127 - 126)) P_126 = some P_127 := by
  decide +kernel
theorem run_128 : PackedCount.runC 288 983 0 160 (127 + 1) ((bins.drop 127).take (128 - 127)) P_127 = some P_128 := by
  decide +kernel
theorem run_129 : PackedCount.runC 288 983 0 160 (128 + 1) ((bins.drop 128).take (129 - 128)) P_128 = some P_129 := by
  decide +kernel
theorem run_130 : PackedCount.runC 288 983 0 160 (129 + 1) ((bins.drop 129).take (130 - 129)) P_129 = some P_130 := by
  decide +kernel
theorem run_131 : PackedCount.runC 288 983 0 160 (130 + 1) ((bins.drop 130).take (131 - 130)) P_130 = some P_131 := by
  decide +kernel
theorem run_132 : PackedCount.runC 288 983 0 160 (131 + 1) ((bins.drop 131).take (132 - 131)) P_131 = some P_132 := by
  decide +kernel
theorem run_133 : PackedCount.runC 288 983 0 160 (132 + 1) ((bins.drop 132).take (133 - 132)) P_132 = some P_133 := by
  decide +kernel
theorem run_134 : PackedCount.runC 288 983 0 160 (133 + 1) ((bins.drop 133).take (134 - 133)) P_133 = some P_134 := by
  decide +kernel
theorem run_135 : PackedCount.runC 288 983 0 160 (134 + 1) ((bins.drop 134).take (135 - 134)) P_134 = some P_135 := by
  decide +kernel
theorem run_136 : PackedCount.runC 288 983 0 160 (135 + 1) ((bins.drop 135).take (136 - 135)) P_135 = some P_136 := by
  decide +kernel
theorem run_137 : PackedCount.runC 288 983 0 160 (136 + 1) ((bins.drop 136).take (137 - 136)) P_136 = some P_137 := by
  decide +kernel
theorem run_138 : PackedCount.runC 288 983 0 160 (137 + 1) ((bins.drop 137).take (138 - 137)) P_137 = some P_138 := by
  decide +kernel
theorem run_139 : PackedCount.runC 288 983 0 160 (138 + 1) ((bins.drop 138).take (139 - 138)) P_138 = some P_139 := by
  decide +kernel
theorem run_140 : PackedCount.runC 288 983 0 160 (139 + 1) ((bins.drop 139).take (140 - 139)) P_139 = some P_140 := by
  decide +kernel
theorem run_141 : PackedCount.runC 288 983 0 160 (140 + 1) ((bins.drop 140).take (141 - 140)) P_140 = some P_141 := by
  decide +kernel
theorem run_142 : PackedCount.runC 288 983 0 160 (141 + 1) ((bins.drop 141).take (142 - 141)) P_141 = some P_142 := by
  decide +kernel
theorem run_143 : PackedCount.runC 288 983 0 160 (142 + 1) ((bins.drop 142).take (143 - 142)) P_142 = some P_143 := by
  decide +kernel
theorem run_144 : PackedCount.runC 288 983 0 160 (143 + 1) ((bins.drop 143).take (144 - 143)) P_143 = some P_144 := by
  decide +kernel
theorem run_145 : PackedCount.runC 288 983 0 160 (144 + 1) ((bins.drop 144).take (145 - 144)) P_144 = some P_145 := by
  decide +kernel
theorem run_146 : PackedCount.runC 288 983 0 160 (145 + 1) ((bins.drop 145).take (146 - 145)) P_145 = some P_146 := by
  decide +kernel
theorem run_147 : PackedCount.runC 288 983 0 160 (146 + 1) ((bins.drop 146).take (147 - 146)) P_146 = some P_147 := by
  decide +kernel
theorem run_148 : PackedCount.runC 288 983 0 160 (147 + 1) ((bins.drop 147).take (148 - 147)) P_147 = some P_148 := by
  decide +kernel
theorem run_149 : PackedCount.runC 288 983 0 160 (148 + 1) ((bins.drop 148).take (149 - 148)) P_148 = some P_149 := by
  decide +kernel
theorem run_150 : PackedCount.runC 288 983 0 160 (149 + 1) ((bins.drop 149).take (150 - 149)) P_149 = some P_150 := by
  decide +kernel
theorem run_151 : PackedCount.runC 288 983 0 160 (150 + 1) ((bins.drop 150).take (151 - 150)) P_150 = some P_151 := by
  decide +kernel
theorem run_152 : PackedCount.runC 288 983 0 160 (151 + 1) ((bins.drop 151).take (152 - 151)) P_151 = some P_152 := by
  decide +kernel
theorem run_153 : PackedCount.runC 288 983 0 160 (152 + 1) ((bins.drop 152).take (153 - 152)) P_152 = some P_153 := by
  decide +kernel
theorem run_154 : PackedCount.runC 288 983 0 160 (153 + 1) ((bins.drop 153).take (154 - 153)) P_153 = some P_154 := by
  decide +kernel
theorem run_155 : PackedCount.runC 288 983 0 160 (154 + 1) ((bins.drop 154).take (155 - 154)) P_154 = some P_155 := by
  decide +kernel
theorem run_156 : PackedCount.runC 288 983 0 160 (155 + 1) ((bins.drop 155).take (156 - 155)) P_155 = some P_156 := by
  decide +kernel
theorem run_157 : PackedCount.runC 288 983 0 160 (156 + 1) ((bins.drop 156).take (157 - 156)) P_156 = some P_157 := by
  decide +kernel
theorem run_158 : PackedCount.runC 288 983 0 160 (157 + 1) ((bins.drop 157).take (158 - 157)) P_157 = some P_158 := by
  decide +kernel
theorem run_159 : PackedCount.runC 288 983 0 160 (158 + 1) ((bins.drop 158).take (159 - 158)) P_158 = some P_159 := by
  decide +kernel
theorem run_160 : PackedCount.runC 288 983 0 160 (159 + 1) ((bins.drop 159).take (160 - 159)) P_159 = some P_160 := by
  decide +kernel
theorem run_161 : PackedCount.runC 288 983 0 160 (160 + 1) ((bins.drop 160).take (161 - 160)) P_160 = some P_161 := by
  decide +kernel
theorem run_162 : PackedCount.runC 288 983 0 160 (161 + 1) ((bins.drop 161).take (162 - 161)) P_161 = some P_162 := by
  decide +kernel
theorem run_163 : PackedCount.runC 288 983 0 160 (162 + 1) ((bins.drop 162).take (163 - 162)) P_162 = some P_163 := by
  decide +kernel
theorem run_164 : PackedCount.runC 288 983 0 160 (163 + 1) ((bins.drop 163).take (164 - 163)) P_163 = some P_164 := by
  decide +kernel
theorem run_165 : PackedCount.runC 288 983 0 160 (164 + 1) ((bins.drop 164).take (165 - 164)) P_164 = some P_165 := by
  decide +kernel
theorem run_166 : PackedCount.runC 288 983 0 160 (165 + 1) ((bins.drop 165).take (166 - 165)) P_165 = some P_166 := by
  decide +kernel
theorem run_167 : PackedCount.runC 288 983 0 160 (166 + 1) ((bins.drop 166).take (167 - 166)) P_166 = some P_167 := by
  decide +kernel
theorem run_168 : PackedCount.runC 288 983 0 160 (167 + 1) ((bins.drop 167).take (168 - 167)) P_167 = some P_168 := by
  decide +kernel
theorem run_169 : PackedCount.runC 288 983 0 160 (168 + 1) ((bins.drop 168).take (169 - 168)) P_168 = some P_169 := by
  decide +kernel
theorem run_170 : PackedCount.runC 288 983 0 160 (169 + 1) ((bins.drop 169).take (170 - 169)) P_169 = some P_170 := by
  decide +kernel
theorem run_171 : PackedCount.runC 288 983 0 160 (170 + 1) ((bins.drop 170).take (171 - 170)) P_170 = some P_171 := by
  decide +kernel
theorem run_172 : PackedCount.runC 288 983 0 160 (171 + 1) ((bins.drop 171).take (172 - 171)) P_171 = some P_172 := by
  decide +kernel
theorem run_173 : PackedCount.runC 288 983 0 160 (172 + 1) ((bins.drop 172).take (173 - 172)) P_172 = some P_173 := by
  decide +kernel
theorem run_174 : PackedCount.runC 288 983 0 160 (173 + 1) ((bins.drop 173).take (174 - 173)) P_173 = some P_174 := by
  decide +kernel

end PCT8L
end BuchstabSwitchingK2.FiniteSlabs
