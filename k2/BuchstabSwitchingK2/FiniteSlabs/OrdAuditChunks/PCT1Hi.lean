import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PCT1Hi_S0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PCT1Hi_S1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

namespace BuchstabSwitchingK2.FiniteSlabs
namespace PCT1Hi

/-- The tilted packed support-count states at the checkpoints dominate `rosserSupportCount`. -/
theorem ok_0 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 0 P_0 :=
  PackedCount.packedCountOK_init (by decide) (by decide) (by decide) init_ok
theorem ok_25 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 25 P_25 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_25 ok_0
theorem ok_89 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 89 P_89 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_89 ok_25
theorem ok_166 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 166 P_166 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_166 ok_89
theorem ok_170 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 170 P_170 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_170 ok_166
theorem ok_173 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 173 P_173 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_173 ok_170
theorem ok_177 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 177 P_177 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_177 ok_173
theorem ok_180 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 180 P_180 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_180 ok_177
theorem ok_184 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 184 P_184 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_184 ok_180
theorem ok_187 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 187 P_187 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_187 ok_184
theorem ok_191 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 191 P_191 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_191 ok_187
theorem ok_194 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 194 P_194 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_194 ok_191
theorem ok_197 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 197 P_197 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_197 ok_194
theorem ok_201 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 201 P_201 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_201 ok_197
theorem ok_204 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 204 P_204 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_204 ok_201
theorem ok_210 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 210 P_210 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_210 ok_204
theorem ok_215 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 215 P_215 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_215 ok_210
theorem ok_220 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 220 P_220 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_220 ok_215
theorem ok_225 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 225 P_225 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_225 ok_220
theorem ok_230 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 230 P_230 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_230 ok_225
theorem ok_235 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 235 P_235 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_235 ok_230
theorem ok_241 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 241 P_241 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_241 ok_235
theorem ok_246 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 246 P_246 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_246 ok_241
theorem ok_251 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 251 P_251 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_251 ok_246
theorem ok_256 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 256 P_256 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_256 ok_251
theorem ok_261 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 261 P_261 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_261 ok_256
theorem ok_267 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 267 P_267 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_267 ok_261
theorem ok_272 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 272 P_272 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_272 ok_267
theorem ok_279 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 279 P_279 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_279 ok_272
theorem ok_286 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 286 P_286 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_286 ok_279
theorem ok_293 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 293 P_293 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_293 ok_286
theorem ok_301 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 301 P_301 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_301 ok_293
theorem ok_308 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 308 P_308 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_308 ok_301
theorem ok_315 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 315 P_315 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_315 ok_308
theorem ok_322 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 322 P_322 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_322 ok_315
theorem ok_329 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 329 P_329 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_329 ok_322
theorem ok_337 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 337 P_337 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_337 ok_329
theorem ok_344 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 344 P_344 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_344 ok_337
theorem ok_348 : PackedCount.PackedCountOK (bins18For 1) 272 1963 128 136 32 87 1 348 P_348 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_348 ok_344

end PCT1Hi
end BuchstabSwitchingK2.FiniteSlabs
