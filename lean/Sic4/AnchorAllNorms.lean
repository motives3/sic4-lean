import Sic4.AnchorNormBatch0
import Sic4.AnchorNormBatch1
import Sic4.AnchorNormBatch2
import Sic4.AnchorNormBatch3
import Sic4.AnchorNormBatch4
import Sic4.AnchorNormBatch5
import Sic4.AnchorNormBatch6
import Sic4.AnchorNormBatch7
import Sic4.AnchorNormBatch8
import Sic4.AnchorNormBatch9
import Sic4.AnchorNormBatch10
import Sic4.AnchorNormBatch11
import Sic4.AnchorScaleChecks

/-! The squared scale estimates are verified directly from the packed
rows, the integer change of parameter and the twelve selector lists. -/
namespace Sic4.Anchor.Data

set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

private theorem norms0 (k : Fin 31) : FitsNorm (31 * 0 + k.val) := by
  fin_cases k
  · exact normBatch0
  · exact normBatch1
  · exact normBatch2
  · exact normBatch3
  · exact normBatch4
  · exact normBatch5
  · exact normBatch6
  · exact normBatch7
  · exact normBatch8
  · exact normBatch9
  · exact normBatch10
  · exact normBatch11
  · exact normBatch12
  · exact normBatch13
  · exact normBatch14
  · exact normBatch15
  · exact normBatch16
  · exact normBatch17
  · exact normBatch18
  · exact normBatch19
  · exact normBatch20
  · exact normBatch21
  · exact normBatch22
  · exact normBatch23
  · exact normBatch24
  · exact normBatch25
  · exact normBatch26
  · exact normBatch27
  · exact normBatch28
  · exact normBatch29
  · exact normBatch30

private theorem norms1 (k : Fin 31) : FitsNorm (31 * 1 + k.val) := by
  fin_cases k
  · exact normBatch31
  · exact normBatch32
  · exact normBatch33
  · exact normBatch34
  · exact normBatch35
  · exact normBatch36
  · exact normBatch37
  · exact normBatch38
  · exact normBatch39
  · exact normBatch40
  · exact normBatch41
  · exact normBatch42
  · exact normBatch43
  · exact normBatch44
  · exact normBatch45
  · exact normBatch46
  · exact normBatch47
  · exact normBatch48
  · exact normBatch49
  · exact normBatch50
  · exact normBatch51
  · exact normBatch52
  · exact normBatch53
  · exact normBatch54
  · exact normBatch55
  · exact normBatch56
  · exact normBatch57
  · exact normBatch58
  · exact normBatch59
  · exact normBatch60
  · exact normBatch61

private theorem norms2 (k : Fin 31) : FitsNorm (31 * 2 + k.val) := by
  fin_cases k
  · exact normBatch62
  · exact normBatch63
  · exact normBatch64
  · exact normBatch65
  · exact normBatch66
  · exact normBatch67
  · exact normBatch68
  · exact normBatch69
  · exact normBatch70
  · exact normBatch71
  · exact normBatch72
  · exact normBatch73
  · exact normBatch74
  · exact normBatch75
  · exact normBatch76
  · exact normBatch77
  · exact normBatch78
  · exact normBatch79
  · exact normBatch80
  · exact normBatch81
  · exact normBatch82
  · exact normBatch83
  · exact normBatch84
  · exact normBatch85
  · exact normBatch86
  · exact normBatch87
  · exact normBatch88
  · exact normBatch89
  · exact normBatch90
  · exact normBatch91
  · exact normBatch92

private theorem norms3 (k : Fin 31) : FitsNorm (31 * 3 + k.val) := by
  fin_cases k
  · exact normBatch93
  · exact normBatch94
  · exact normBatch95
  · exact normBatch96
  · exact normBatch97
  · exact normBatch98
  · exact normBatch99
  · exact normBatch100
  · exact normBatch101
  · exact normBatch102
  · exact normBatch103
  · exact normBatch104
  · exact normBatch105
  · exact normBatch106
  · exact normBatch107
  · exact normBatch108
  · exact normBatch109
  · exact normBatch110
  · exact normBatch111
  · exact normBatch112
  · exact normBatch113
  · exact normBatch114
  · exact normBatch115
  · exact normBatch116
  · exact normBatch117
  · exact normBatch118
  · exact normBatch119
  · exact normBatch120
  · exact normBatch121
  · exact normBatch122
  · exact normBatch123

private theorem norms4 (k : Fin 31) : FitsNorm (31 * 4 + k.val) := by
  fin_cases k
  · exact normBatch124
  · exact normBatch125
  · exact normBatch126
  · exact normBatch127
  · exact normBatch128
  · exact normBatch129
  · exact normBatch130
  · exact normBatch131
  · exact normBatch132
  · exact normBatch133
  · exact normBatch134
  · exact normBatch135
  · exact normBatch136
  · exact normBatch137
  · exact normBatch138
  · exact normBatch139
  · exact normBatch140
  · exact normBatch141
  · exact normBatch142
  · exact normBatch143
  · exact normBatch144
  · exact normBatch145
  · exact normBatch146
  · exact normBatch147
  · exact normBatch148
  · exact normBatch149
  · exact normBatch150
  · exact normBatch151
  · exact normBatch152
  · exact normBatch153
  · exact normBatch154

private theorem norms5 (k : Fin 31) : FitsNorm (31 * 5 + k.val) := by
  fin_cases k
  · exact normBatch155
  · exact normBatch156
  · exact normBatch157
  · exact normBatch158
  · exact normBatch159
  · exact normBatch160
  · exact normBatch161
  · exact normBatch162
  · exact normBatch163
  · exact normBatch164
  · exact normBatch165
  · exact normBatch166
  · exact normBatch167
  · exact normBatch168
  · exact normBatch169
  · exact normBatch170
  · exact normBatch171
  · exact normBatch172
  · exact normBatch173
  · exact normBatch174
  · exact normBatch175
  · exact normBatch176
  · exact normBatch177
  · exact normBatch178
  · exact normBatch179
  · exact normBatch180
  · exact normBatch181
  · exact normBatch182
  · exact normBatch183
  · exact normBatch184
  · exact normBatch185

private theorem norms6 (k : Fin 31) : FitsNorm (31 * 6 + k.val) := by
  fin_cases k
  · exact normBatch186
  · exact normBatch187
  · exact normBatch188
  · exact normBatch189
  · exact normBatch190
  · exact normBatch191
  · exact normBatch192
  · exact normBatch193
  · exact normBatch194
  · exact normBatch195
  · exact normBatch196
  · exact normBatch197
  · exact normBatch198
  · exact normBatch199
  · exact normBatch200
  · exact normBatch201
  · exact normBatch202
  · exact normBatch203
  · exact normBatch204
  · exact normBatch205
  · exact normBatch206
  · exact normBatch207
  · exact normBatch208
  · exact normBatch209
  · exact normBatch210
  · exact normBatch211
  · exact normBatch212
  · exact normBatch213
  · exact normBatch214
  · exact normBatch215
  · exact normBatch216

private theorem norms7 (k : Fin 31) : FitsNorm (31 * 7 + k.val) := by
  fin_cases k
  · exact normBatch217
  · exact normBatch218
  · exact normBatch219
  · exact normBatch220
  · exact normBatch221
  · exact normBatch222
  · exact normBatch223
  · exact normBatch224
  · exact normBatch225
  · exact normBatch226
  · exact normBatch227
  · exact normBatch228
  · exact normBatch229
  · exact normBatch230
  · exact normBatch231
  · exact normBatch232
  · exact normBatch233
  · exact normBatch234
  · exact normBatch235
  · exact normBatch236
  · exact normBatch237
  · exact normBatch238
  · exact normBatch239
  · exact normBatch240
  · exact normBatch241
  · exact normBatch242
  · exact normBatch243
  · exact normBatch244
  · exact normBatch245
  · exact normBatch246
  · exact normBatch247

private theorem norms8 (k : Fin 31) : FitsNorm (31 * 8 + k.val) := by
  fin_cases k
  · exact normBatch248
  · exact normBatch249
  · exact normBatch250
  · exact normBatch251
  · exact normBatch252
  · exact normBatch253
  · exact normBatch254
  · exact normBatch255
  · exact normBatch256
  · exact normBatch257
  · exact normBatch258
  · exact normBatch259
  · exact normBatch260
  · exact normBatch261
  · exact normBatch262
  · exact normBatch263
  · exact normBatch264
  · exact normBatch265
  · exact normBatch266
  · exact normBatch267
  · exact normBatch268
  · exact normBatch269
  · exact normBatch270
  · exact normBatch271
  · exact normBatch272
  · exact normBatch273
  · exact normBatch274
  · exact normBatch275
  · exact normBatch276
  · exact normBatch277
  · exact normBatch278

private theorem norms9 (k : Fin 31) : FitsNorm (31 * 9 + k.val) := by
  fin_cases k
  · exact normBatch279
  · exact normBatch280
  · exact normBatch281
  · exact normBatch282
  · exact normBatch283
  · exact normBatch284
  · exact normBatch285
  · exact normBatch286
  · exact normBatch287
  · exact normBatch288
  · exact normBatch289
  · exact normBatch290
  · exact normBatch291
  · exact normBatch292
  · exact normBatch293
  · exact normBatch294
  · exact normBatch295
  · exact normBatch296
  · exact normBatch297
  · exact normBatch298
  · exact normBatch299
  · exact normBatch300
  · exact normBatch301
  · exact normBatch302
  · exact normBatch303
  · exact normBatch304
  · exact normBatch305
  · exact normBatch306
  · exact normBatch307
  · exact normBatch308
  · exact normBatch309

private theorem norms10 (k : Fin 31) : FitsNorm (31 * 10 + k.val) := by
  fin_cases k
  · exact normBatch310
  · exact normBatch311
  · exact normBatch312
  · exact normBatch313
  · exact normBatch314
  · exact normBatch315
  · exact normBatch316
  · exact normBatch317
  · exact normBatch318
  · exact normBatch319
  · exact normBatch320
  · exact normBatch321
  · exact normBatch322
  · exact normBatch323
  · exact normBatch324
  · exact normBatch325
  · exact normBatch326
  · exact normBatch327
  · exact normBatch328
  · exact normBatch329
  · exact normBatch330
  · exact normBatch331
  · exact normBatch332
  · exact normBatch333
  · exact normBatch334
  · exact normBatch335
  · exact normBatch336
  · exact normBatch337
  · exact normBatch338
  · exact normBatch339
  · exact normBatch340

private theorem norms11 (k : Fin 31) : FitsNorm (31 * 11 + k.val) := by
  fin_cases k
  · exact normBatch341
  · exact normBatch342
  · exact normBatch343
  · exact normBatch344
  · exact normBatch345
  · exact normBatch346
  · exact normBatch347
  · exact normBatch348
  · exact normBatch349
  · exact normBatch350
  · exact normBatch351
  · exact normBatch352
  · exact normBatch353
  · exact normBatch354
  · exact normBatch355
  · exact normBatch356
  · exact normBatch357
  · exact normBatch358
  · exact normBatch359
  · exact normBatch360
  · exact normBatch361
  · exact normBatch362
  · exact normBatch363
  · exact normBatch364
  · exact normBatch365
  · exact normBatch366
  · exact normBatch367
  · exact normBatch368
  · exact normBatch369
  · exact normBatch370
  · exact normBatch371

private theorem all_norms (j : Fin 12) (k : Fin 31) : FitsNorm (31*j.val+k.val) := by
  fin_cases j
  · exact norms0 k
  · exact norms1 k
  · exact norms2 k
  · exact norms3 k
  · exact norms4 k
  · exact norms5 k
  · exact norms6 k
  · exact norms7 k
  · exact norms8 k
  · exact norms9 k
  · exact norms10 k
  · exact norms11 k

theorem values_le (t : Fin 16384) : scaleValue t ≤ (v t.val : ℤ) := by
  apply use_norms _ t
  intro i
  have eq : 31 * (i.val / 31) + i.val % 31 = i.val := by omega
  have h := all_norms ⟨i.val / 31, by omega⟩ ⟨i.val % 31, by omega⟩
  simpa only [eq] using h

theorem scales_checked (b : Fin 12) : Round.estimate (fixedInput b) ≤ (512 * 2^12)^2 :=
  all_scales values_le b

end Sic4.Anchor.Data
