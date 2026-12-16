module

public import Spencer.Empirical.CubicCover
public import Spencer.Empirical.A269956PriceBase
public import Spencer.Empirical.A269956Panel000
public import Spencer.Empirical.A269956Panel001
public import Spencer.Empirical.A269956Panel002
public import Spencer.Empirical.A269956Panel003
public import Spencer.Empirical.A269956Panel004
public import Spencer.Empirical.A269956Panel005
public import Spencer.Empirical.A269956Panel006
public import Spencer.Empirical.A269956Panel007
public import Spencer.Empirical.A269956Panel008
public import Spencer.Empirical.A269956Panel009
public import Spencer.Empirical.A269956Panel010
public import Spencer.Empirical.A269956Panel011
public import Spencer.Empirical.A269956Panel012
public import Spencer.Empirical.A269956Panel013
public import Spencer.Empirical.A269956Panel014
public import Spencer.Empirical.A269956Panel015
public import Spencer.Empirical.A269956Panel016
public import Spencer.Empirical.A269956Panel017
public import Spencer.Empirical.A269956Panel018
public import Spencer.Empirical.A269956Panel019
public import Spencer.Empirical.A269956Panel020
public import Spencer.Empirical.A269956Panel021
public import Spencer.Empirical.A269956Panel022
public import Spencer.Empirical.A269956Panel023
public import Spencer.Empirical.A269956Panel024
public import Spencer.Empirical.A269956Panel025
public import Spencer.Empirical.A269956Panel026
public import Spencer.Empirical.A269956Panel027
public import Spencer.Empirical.A269956Panel028
public import Spencer.Empirical.A269956Panel029
public import Spencer.Empirical.A269956Panel030
public import Spencer.Empirical.A269956Panel031
public import Spencer.Empirical.A269956Panel032
public import Spencer.Empirical.A269956Panel033
public import Spencer.Empirical.A269956Panel034
public import Spencer.Empirical.A269956Panel035
public import Spencer.Empirical.A269956Panel036
public import Spencer.Empirical.A269956Panel037
public import Spencer.Empirical.A269956Panel038

@[expose] public section

namespace Spencer.Empirical.A269956
open Cubic.Price

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

structure CertifiedPrices : Prop where
  p000 : chart.good P000
  p001 : chart.good P001
  p002 : chart.good P002
  p003 : chart.good P003
  p004 : chart.good P004
  p005 : chart.good P005
  p006 : chart.good P006
  p007 : chart.good P007
  p008 : chart.good P008
  p009 : chart.good P009
  p010 : chart.good P010
  p011 : chart.good P011
  p012 : chart.good P012
  p013 : chart.good P013
  p014 : chart.good P014
  p015 : chart.good P015
  p016 : chart.good P016
  p017 : chart.good P017
  p018 : chart.good P018
  p019 : chart.good P019
  p020 : chart.good P020
  p021 : chart.good P021
  p022 : chart.good P022
  p023 : chart.good P023
  p024 : chart.good P024
  p025 : chart.good P025
  p026 : chart.good P026
  p027 : chart.good P027
  p028 : chart.good P028
  p029 : chart.good P029
  p030 : chart.good P030
  p031 : chart.good P031
  p032 : chart.good P032
  p033 : chart.good P033
  p034 : chart.good P034
  p035 : chart.good P035
  p036 : chart.good P036
  p037 : chart.good P037
  p038 : chart.good P038
  p039 : chart.good P039
  p040 : chart.good P040
  p041 : chart.good P041
  p042 : chart.good P042
  p043 : chart.good P043
  p044 : chart.good P044
  p045 : chart.good P045
  p046 : chart.good P046
  p047 : chart.good P047
  p048 : chart.good P048
  p049 : chart.good P049
  p050 : chart.good P050
  p051 : chart.good P051
  p052 : chart.good P052
  p053 : chart.good P053
  p054 : chart.good P054
  p055 : chart.good P055
  p056 : chart.good P056
  p057 : chart.good P057
  p058 : chart.good P058
  p059 : chart.good P059
  p060 : chart.good P060
  p061 : chart.good P061
  p062 : chart.good P062
  p063 : chart.good P063
  p064 : chart.good P064
  p065 : chart.good P065
  p066 : chart.good P066
  p067 : chart.good P067
  p068 : chart.good P068
  p069 : chart.good P069
  p070 : chart.good P070
  p071 : chart.good P071
  p072 : chart.good P072
  p073 : chart.good P073
  p074 : chart.good P074
  p075 : chart.good P075
  p076 : chart.good P076
  p077 : chart.good P077
  p078 : chart.good P078
  p079 : chart.good P079
  p080 : chart.good P080
  p081 : chart.good P081
  p082 : chart.good P082
  p083 : chart.good P083
  p084 : chart.good P084
  p085 : chart.good P085
  p086 : chart.good P086
  p087 : chart.good P087
  p088 : chart.good P088
  p089 : chart.good P089
  p090 : chart.good P090
  p091 : chart.good P091
  p092 : chart.good P092
  p093 : chart.good P093
  p094 : chart.good P094
  p095 : chart.good P095
  p096 : chart.good P096
  p097 : chart.good P097
  p098 : chart.good P098
  p099 : chart.good P099
  p100 : chart.good P100
  p101 : chart.good P101
  p102 : chart.good P102
  p103 : chart.good P103
  p104 : chart.good P104
  p105 : chart.good P105
  p106 : chart.good P106
  p107 : chart.good P107
  p108 : chart.good P108
  p109 : chart.good P109
  p110 : chart.good P110
  p111 : chart.good P111
  p112 : chart.good P112
  p113 : chart.good P113
  p114 : chart.good P114
  p115 : chart.good P115
  p116 : chart.good P116
  p117 : chart.good P117
  p118 : chart.good P118
  p119 : chart.good P119
  p120 : chart.good P120
  p121 : chart.good P121
  p122 : chart.good P122
  p123 : chart.good P123
  p124 : chart.good P124
  p125 : chart.good P125
  p126 : chart.good P126
  p127 : chart.good P127
  p128 : chart.good P128
  p129 : chart.good P129
  p130 : chart.good P130
  p131 : chart.good P131
  p132 : chart.good P132
  p133 : chart.good P133
  p134 : chart.good P134
  p135 : chart.good P135
  p136 : chart.good P136
  p137 : chart.good P137
  p138 : chart.good P138
  p139 : chart.good P139
  p140 : chart.good P140
  p141 : chart.good P141
  p142 : chart.good P142
  p143 : chart.good P143
  p144 : chart.good P144
  p145 : chart.good P145
  p146 : chart.good P146
  p147 : chart.good P147
  p148 : chart.good P148
  p149 : chart.good P149
  p150 : chart.good P150
  p151 : chart.good P151
  p152 : chart.good P152
  p153 : chart.good P153
  p154 : chart.good P154
  p155 : chart.good P155
  p156 : chart.good P156
  p157 : chart.good P157
  p158 : chart.good P158
  p159 : chart.good P159
  p160 : chart.good P160
  p161 : chart.good P161
  p162 : chart.good P162
  p163 : chart.good P163
  p164 : chart.good P164
  p165 : chart.good P165
  p166 : chart.good P166
  p167 : chart.good P167
  p168 : chart.good P168
  p169 : chart.good P169
  p170 : chart.good P170
  p171 : chart.good P171
  p172 : chart.good P172
  p173 : chart.good P173
  p174 : chart.good P174
  p175 : chart.good P175
  p176 : chart.good P176
  p177 : chart.good P177
  p178 : chart.good P178
  p179 : chart.good P179
  p180 : chart.good P180
  p181 : chart.good P181
  p182 : chart.good P182
  p183 : chart.good P183
  p184 : chart.good P184
  p185 : chart.good P185
  p186 : chart.good P186
  p187 : chart.good P187
  p188 : chart.good P188
  p189 : chart.good P189
  p190 : chart.good P190
  p191 : chart.good P191
  p192 : chart.good P192
  p193 : chart.good P193
  p194 : chart.good P194
  p195 : chart.good P195
  p196 : chart.good P196
  p197 : chart.good P197
  p198 : chart.good P198
  p199 : chart.good P199
  p200 : chart.good P200
  p201 : chart.good P201
  p202 : chart.good P202
  p203 : chart.good P203
  p204 : chart.good P204
  p205 : chart.good P205
  p206 : chart.good P206
  p207 : chart.good P207
  p208 : chart.good P208
  p209 : chart.good P209
  p210 : chart.good P210
  p211 : chart.good P211
  p212 : chart.good P212
  p213 : chart.good P213
  p214 : chart.good P214
  p215 : chart.good P215
  p216 : chart.good P216
  p217 : chart.good P217
  p218 : chart.good P218
  p219 : chart.good P219
  p220 : chart.good P220
  p221 : chart.good P221
  p222 : chart.good P222
  p223 : chart.good P223
  p224 : chart.good P224
  p225 : chart.good P225
  p226 : chart.good P226
  p227 : chart.good P227
  p228 : chart.good P228
  p229 : chart.good P229
  p230 : chart.good P230
  p231 : chart.good P231
  p232 : chart.good P232
  p233 : chart.good P233
  p234 : chart.good P234
  p235 : chart.good P235
  p236 : chart.good P236
  p237 : chart.good P237
  p238 : chart.good P238
  p239 : chart.good P239
  p240 : chart.good P240
  p241 : chart.good P241
  p242 : chart.good P242
  p243 : chart.good P243
  p244 : chart.good P244
  p245 : chart.good P245
  p246 : chart.good P246
  p247 : chart.good P247
  p248 : chart.good P248
  p249 : chart.good P249
  p250 : chart.good P250
  p251 : chart.good P251
  p252 : chart.good P252
  p253 : chart.good P253
  p254 : chart.good P254
  p255 : chart.good P255
  p256 : chart.good P256
  p257 : chart.good P257
  p258 : chart.good P258
  p259 : chart.good P259
  p260 : chart.good P260
  p261 : chart.good P261
  p262 : chart.good P262
  p263 : chart.good P263
  p264 : chart.good P264
  p265 : chart.good P265
  p266 : chart.good P266
  p267 : chart.good P267
  p268 : chart.good P268
  p269 : chart.good P269
  p270 : chart.good P270
  p271 : chart.good P271
  p272 : chart.good P272
  p273 : chart.good P273
  p274 : chart.good P274
  p275 : chart.good P275
  p276 : chart.good P276
  p277 : chart.good P277
  p278 : chart.good P278
  p279 : chart.good P279
  p280 : chart.good P280
  p281 : chart.good P281
  p282 : chart.good P282
  p283 : chart.good P283
  p284 : chart.good P284
  p285 : chart.good P285
  p286 : chart.good P286
  p287 : chart.good P287
  p288 : chart.good P288
  p289 : chart.good P289
  p290 : chart.good P290
  p291 : chart.good P291
  p292 : chart.good P292
  p293 : chart.good P293
  p294 : chart.good P294
  p295 : chart.good P295
  p296 : chart.good P296
  p297 : chart.good P297
  p298 : chart.good P298
  p299 : chart.good P299
  p300 : chart.good P300
  p301 : chart.good P301
  p302 : chart.good P302
  p303 : chart.good P303
  p304 : chart.good P304

theorem CertifiedPrices.prices (hcert : CertifiedPrices) :
    Wide.Prices lo (59/200) L Lp
    h hv hz hzz g gv gz gzz j jv jz jzz p pv pz pzz := by
  have col000 : chart.covered 10000 0 140 0 10000 :=
    (Chart.split_ξ (x:=6050) (Chart.split_ξ (x:=3500) (Chart.split_ξ (x:=1350) (Chart.leaf (P:=P000) hcert.p000)
    (Chart.split_ξ (x:=2550) (Chart.leaf (P:=P001) hcert.p001)
    (Chart.leaf (P:=P002) hcert.p002)))
    (Chart.split_ξ (x:=4840) (Chart.split_ξ (x:=4250) (Chart.leaf (P:=P003) hcert.p003)
    (Chart.leaf (P:=P004) hcert.p004))
    (Chart.split_ξ (x:=5400) (Chart.leaf (P:=P005) hcert.p005)
    (Chart.leaf (P:=P006) hcert.p006))))
    (Chart.split_ξ (x:=7900) (Chart.split_ξ (x:=7140) (Chart.split_ξ (x:=6650) (Chart.leaf (P:=P007) hcert.p007)
    (Chart.leaf (P:=P008) hcert.p008))
    (Chart.split_ξ (x:=7550) (Chart.leaf (P:=P009) hcert.p009)
    (Chart.leaf (P:=P010) hcert.p010)))
    (Chart.split_ξ (x:=8440) (Chart.split_ξ (x:=8180) (Chart.leaf (P:=P011) hcert.p011)
    (Chart.leaf (P:=P012) hcert.p012))
    (Chart.split_ξ (x:=9000) (Chart.leaf (P:=P013) hcert.p013)
    (Chart.leaf (P:=P014) hcert.p014)))))
  have col001 : chart.covered 10000 140 340 0 10000 :=
    (Chart.split_ξ (x:=6050) (Chart.split_ξ (x:=3500) (Chart.split_ξ (x:=1350) (Chart.leaf (P:=P015) hcert.p015)
    (Chart.split_ξ (x:=2550) (Chart.leaf (P:=P016) hcert.p016)
    (Chart.leaf (P:=P017) hcert.p017)))
    (Chart.split_ξ (x:=4840) (Chart.split_ξ (x:=4250) (Chart.leaf (P:=P018) hcert.p018)
    (Chart.leaf (P:=P019) hcert.p019))
    (Chart.split_ξ (x:=5400) (Chart.leaf (P:=P020) hcert.p020)
    (Chart.leaf (P:=P021) hcert.p021))))
    (Chart.split_ξ (x:=7900) (Chart.split_ξ (x:=7140) (Chart.split_ξ (x:=6650) (Chart.leaf (P:=P022) hcert.p022)
    (Chart.leaf (P:=P023) hcert.p023))
    (Chart.split_ξ (x:=7550) (Chart.leaf (P:=P024) hcert.p024)
    (Chart.leaf (P:=P025) hcert.p025)))
    (Chart.split_ξ (x:=8440) (Chart.split_ξ (x:=8180) (Chart.leaf (P:=P026) hcert.p026)
    (Chart.leaf (P:=P027) hcert.p027))
    (Chart.split_ξ (x:=9000) (Chart.leaf (P:=P028) hcert.p028)
    (Chart.leaf (P:=P029) hcert.p029)))))
  have col002 : chart.covered 10000 340 640 0 10000 :=
    (Chart.split_ξ (x:=6050) (Chart.split_ξ (x:=3500) (Chart.split_ξ (x:=1350) (Chart.leaf (P:=P030) hcert.p030)
    (Chart.split_ξ (x:=2550) (Chart.leaf (P:=P031) hcert.p031)
    (Chart.leaf (P:=P032) hcert.p032)))
    (Chart.split_ξ (x:=4840) (Chart.split_ξ (x:=4250) (Chart.leaf (P:=P033) hcert.p033)
    (Chart.leaf (P:=P034) hcert.p034))
    (Chart.split_ξ (x:=5400) (Chart.leaf (P:=P035) hcert.p035)
    (Chart.leaf (P:=P036) hcert.p036))))
    (Chart.split_ξ (x:=7900) (Chart.split_ξ (x:=7140) (Chart.split_ξ (x:=6650) (Chart.leaf (P:=P037) hcert.p037)
    (Chart.leaf (P:=P038) hcert.p038))
    (Chart.split_ξ (x:=7550) (Chart.leaf (P:=P039) hcert.p039)
    (Chart.leaf (P:=P040) hcert.p040)))
    (Chart.split_ξ (x:=8440) (Chart.split_ξ (x:=8180) (Chart.leaf (P:=P041) hcert.p041)
    (Chart.leaf (P:=P042) hcert.p042))
    (Chart.split_ξ (x:=9000) (Chart.leaf (P:=P043) hcert.p043)
    (Chart.leaf (P:=P044) hcert.p044)))))
  have col003 : chart.covered 10000 640 1040 0 10000 :=
    (Chart.split_ξ (x:=6050) (Chart.split_ξ (x:=3500) (Chart.split_ξ (x:=1350) (Chart.leaf (P:=P045) hcert.p045)
    (Chart.split_ξ (x:=2550) (Chart.leaf (P:=P046) hcert.p046)
    (Chart.leaf (P:=P047) hcert.p047)))
    (Chart.split_ξ (x:=4840) (Chart.split_ξ (x:=4250) (Chart.leaf (P:=P048) hcert.p048)
    (Chart.leaf (P:=P049) hcert.p049))
    (Chart.split_ξ (x:=5400) (Chart.leaf (P:=P050) hcert.p050)
    (Chart.leaf (P:=P051) hcert.p051))))
    (Chart.split_ξ (x:=7900) (Chart.split_ξ (x:=7140) (Chart.split_ξ (x:=6650) (Chart.leaf (P:=P052) hcert.p052)
    (Chart.leaf (P:=P053) hcert.p053))
    (Chart.split_ξ (x:=7550) (Chart.leaf (P:=P054) hcert.p054)
    (Chart.leaf (P:=P055) hcert.p055)))
    (Chart.split_ξ (x:=8440) (Chart.split_ξ (x:=8180) (Chart.leaf (P:=P056) hcert.p056)
    (Chart.leaf (P:=P057) hcert.p057))
    (Chart.split_ξ (x:=9000) (Chart.leaf (P:=P058) hcert.p058)
    (Chart.leaf (P:=P059) hcert.p059)))))
  have col004 : chart.covered 10000 1040 1500 0 10000 :=
    (Chart.split_ξ (x:=6050) (Chart.split_ξ (x:=3500) (Chart.split_ξ (x:=1350) (Chart.leaf (P:=P060) hcert.p060)
    (Chart.split_ξ (x:=2550) (Chart.leaf (P:=P061) hcert.p061)
    (Chart.leaf (P:=P062) hcert.p062)))
    (Chart.split_ξ (x:=4840) (Chart.split_ξ (x:=4250) (Chart.leaf (P:=P063) hcert.p063)
    (Chart.leaf (P:=P064) hcert.p064))
    (Chart.split_ξ (x:=5400) (Chart.leaf (P:=P065) hcert.p065)
    (Chart.leaf (P:=P066) hcert.p066))))
    (Chart.split_ξ (x:=7900) (Chart.split_ξ (x:=7140) (Chart.split_ξ (x:=6650) (Chart.leaf (P:=P067) hcert.p067)
    (Chart.leaf (P:=P068) hcert.p068))
    (Chart.split_ξ (x:=7550) (Chart.leaf (P:=P069) hcert.p069)
    (Chart.leaf (P:=P070) hcert.p070)))
    (Chart.split_ξ (x:=8440) (Chart.split_ξ (x:=8180) (Chart.leaf (P:=P071) hcert.p071)
    (Chart.leaf (P:=P072) hcert.p072))
    (Chart.split_ξ (x:=9000) (Chart.leaf (P:=P073) hcert.p073)
    (Chart.leaf (P:=P074) hcert.p074)))))
  have col005 : chart.covered 10000 1500 2100 0 10000 :=
    (Chart.split_ξ (x:=6650) (Chart.split_ξ (x:=4250) (Chart.split_ξ (x:=2550) (Chart.split_ξ (x:=1350) (Chart.leaf (P:=P075) hcert.p075)
    (Chart.leaf (P:=P076) hcert.p076))
    (Chart.split_ξ (x:=3500) (Chart.leaf (P:=P077) hcert.p077)
    (Chart.leaf (P:=P078) hcert.p078)))
    (Chart.split_ξ (x:=5400) (Chart.split_ξ (x:=4840) (Chart.leaf (P:=P079) hcert.p079)
    (Chart.leaf (P:=P080) hcert.p080))
    (Chart.split_ξ (x:=6050) (Chart.leaf (P:=P081) hcert.p081)
    (Chart.leaf (P:=P082) hcert.p082))))
    (Chart.split_ξ (x:=8180) (Chart.split_ξ (x:=7550) (Chart.split_ξ (x:=7140) (Chart.leaf (P:=P083) hcert.p083)
    (Chart.leaf (P:=P084) hcert.p084))
    (Chart.split_ξ (x:=7900) (Chart.leaf (P:=P085) hcert.p085)
    (Chart.leaf (P:=P086) hcert.p086)))
    (Chart.split_ξ (x:=9000) (Chart.split_ξ (x:=8440) (Chart.leaf (P:=P087) hcert.p087)
    (Chart.leaf (P:=P088) hcert.p088))
    (Chart.split_ξ (x:=9500) (Chart.leaf (P:=P089) hcert.p089)
    (Chart.leaf (P:=P090) hcert.p090)))))
  have col006 : chart.covered 10000 2100 2850 0 10000 :=
    (Chart.split_ξ (x:=6050) (Chart.split_ξ (x:=3500) (Chart.split_ξ (x:=2550) (Chart.split_ξ (x:=1350) (Chart.leaf (P:=P091) hcert.p091)
    (Chart.leaf (P:=P092) hcert.p092))
    (Chart.split_ξ (x:=3025) (Chart.leaf (P:=P093) hcert.p093)
    (Chart.leaf (P:=P094) hcert.p094)))
    (Chart.split_ξ (x:=4840) (Chart.split_ξ (x:=4250) (Chart.leaf (P:=P095) hcert.p095)
    (Chart.leaf (P:=P096) hcert.p096))
    (Chart.split_ξ (x:=5400) (Chart.leaf (P:=P097) hcert.p097)
    (Chart.leaf (P:=P098) hcert.p098))))
    (Chart.split_ξ (x:=7900) (Chart.split_ξ (x:=7140) (Chart.split_ξ (x:=6650) (Chart.leaf (P:=P099) hcert.p099)
    (Chart.leaf (P:=P100) hcert.p100))
    (Chart.split_ξ (x:=7550) (Chart.leaf (P:=P101) hcert.p101)
    (Chart.leaf (P:=P102) hcert.p102)))
    (Chart.split_ξ (x:=8440) (Chart.split_ξ (x:=8180) (Chart.leaf (P:=P103) hcert.p103)
    (Chart.leaf (P:=P104) hcert.p104))
    (Chart.split_ξ (x:=9000) (Chart.leaf (P:=P105) hcert.p105)
    (Chart.leaf (P:=P106) hcert.p106)))))
  have col007 : chart.covered 10000 2850 3250 0 10000 :=
    (Chart.split_ξ (x:=5400) (Chart.split_ξ (x:=3500) (Chart.split_ξ (x:=1350) (Chart.clip (P:=P107) (a:=2850) (b:=3250) hcert.p107 (by decide))
    (Chart.split_ξ (x:=2550) (Chart.clip (P:=P108) (a:=2850) (b:=3250) hcert.p108 (by decide))
    (Chart.clip (P:=P109) (a:=2850) (b:=3250) hcert.p109 (by decide))))
    (Chart.split_ξ (x:=4250) (Chart.clip (P:=P110) (a:=2850) (b:=3250) hcert.p110 (by decide))
    (Chart.split_ξ (x:=4840) (Chart.clip (P:=P111) (a:=2850) (b:=3250) hcert.p111 (by decide))
    (Chart.clip (P:=P112) (a:=2850) (b:=3250) hcert.p112 (by decide)))))
    (Chart.split_ξ (x:=7140) (Chart.split_ξ (x:=6050) (Chart.clip (P:=P113) (a:=2850) (b:=3250) hcert.p113 (by decide))
    (Chart.split_ξ (x:=6650) (Chart.clip (P:=P114) (a:=2850) (b:=3250) hcert.p114 (by decide))
    (Chart.clip (P:=P115) (a:=2850) (b:=3250) hcert.p115 (by decide))))
    (Chart.split_ξ (x:=8200) (Chart.split_ξ (x:=7800) (Chart.clip (P:=P116) (a:=2850) (b:=3250) hcert.p116 (by decide))
    (Chart.leaf (P:=P117) hcert.p117))
    (Chart.split_ξ (x:=8600) (Chart.leaf (P:=P118) hcert.p118)
    (Chart.clip (P:=P120) (a:=2850) (b:=3250) hcert.p120 (by decide))))))
  have col008 : chart.covered 10000 3250 3650 0 10000 :=
    (Chart.split_ξ (x:=5400) (Chart.split_ξ (x:=3500) (Chart.split_ξ (x:=1350) (Chart.clip (P:=P107) (a:=3250) (b:=3650) hcert.p107 (by decide))
    (Chart.split_ξ (x:=2550) (Chart.clip (P:=P108) (a:=3250) (b:=3650) hcert.p108 (by decide))
    (Chart.clip (P:=P109) (a:=3250) (b:=3650) hcert.p109 (by decide))))
    (Chart.split_ξ (x:=4250) (Chart.clip (P:=P110) (a:=3250) (b:=3650) hcert.p110 (by decide))
    (Chart.split_ξ (x:=4840) (Chart.clip (P:=P111) (a:=3250) (b:=3650) hcert.p111 (by decide))
    (Chart.clip (P:=P112) (a:=3250) (b:=3650) hcert.p112 (by decide)))))
    (Chart.split_ξ (x:=7140) (Chart.split_ξ (x:=6050) (Chart.clip (P:=P113) (a:=3250) (b:=3650) hcert.p113 (by decide))
    (Chart.split_ξ (x:=6650) (Chart.clip (P:=P114) (a:=3250) (b:=3650) hcert.p114 (by decide))
    (Chart.clip (P:=P115) (a:=3250) (b:=3650) hcert.p115 (by decide))))
    (Chart.split_ξ (x:=7800) (Chart.clip (P:=P116) (a:=3250) (b:=3650) hcert.p116 (by decide))
    (Chart.split_ξ (x:=8600) (Chart.leaf (P:=P119) hcert.p119)
    (Chart.clip (P:=P120) (a:=3250) (b:=3650) hcert.p120 (by decide))))))
  have col009 : chart.covered 10000 3650 4050 0 10000 :=
    (Chart.split_ξ (x:=5400) (Chart.split_ξ (x:=3500) (Chart.split_ξ (x:=1350) (Chart.clip (P:=P121) (a:=3650) (b:=4050) hcert.p121 (by decide))
    (Chart.split_ξ (x:=2550) (Chart.clip (P:=P122) (a:=3650) (b:=4050) hcert.p122 (by decide))
    (Chart.clip (P:=P123) (a:=3650) (b:=4050) hcert.p123 (by decide))))
    (Chart.split_ξ (x:=4250) (Chart.clip (P:=P124) (a:=3650) (b:=4050) hcert.p124 (by decide))
    (Chart.split_ξ (x:=4840) (Chart.clip (P:=P125) (a:=3650) (b:=4050) hcert.p125 (by decide))
    (Chart.clip (P:=P126) (a:=3650) (b:=4050) hcert.p126 (by decide)))))
    (Chart.split_ξ (x:=7140) (Chart.split_ξ (x:=6050) (Chart.clip (P:=P127) (a:=3650) (b:=4050) hcert.p127 (by decide))
    (Chart.split_ξ (x:=6650) (Chart.clip (P:=P128) (a:=3650) (b:=4050) hcert.p128 (by decide))
    (Chart.clip (P:=P129) (a:=3650) (b:=4050) hcert.p129 (by decide))))
    (Chart.split_ξ (x:=8200) (Chart.split_ξ (x:=7800) (Chart.clip (P:=P130) (a:=3650) (b:=4050) hcert.p130 (by decide))
    (Chart.leaf (P:=P131) hcert.p131))
    (Chart.split_ξ (x:=8600) (Chart.leaf (P:=P132) hcert.p132)
    (Chart.clip (P:=P135) (a:=3650) (b:=4050) hcert.p135 (by decide))))))
  have col010 : chart.covered 10000 4050 4450 0 10000 :=
    (Chart.split_ξ (x:=5400) (Chart.split_ξ (x:=3500) (Chart.split_ξ (x:=1350) (Chart.clip (P:=P121) (a:=4050) (b:=4450) hcert.p121 (by decide))
    (Chart.split_ξ (x:=2550) (Chart.clip (P:=P122) (a:=4050) (b:=4450) hcert.p122 (by decide))
    (Chart.clip (P:=P123) (a:=4050) (b:=4450) hcert.p123 (by decide))))
    (Chart.split_ξ (x:=4250) (Chart.clip (P:=P124) (a:=4050) (b:=4450) hcert.p124 (by decide))
    (Chart.split_ξ (x:=4840) (Chart.clip (P:=P125) (a:=4050) (b:=4450) hcert.p125 (by decide))
    (Chart.clip (P:=P126) (a:=4050) (b:=4450) hcert.p126 (by decide)))))
    (Chart.split_ξ (x:=7140) (Chart.split_ξ (x:=6050) (Chart.clip (P:=P127) (a:=4050) (b:=4450) hcert.p127 (by decide))
    (Chart.split_ξ (x:=6650) (Chart.clip (P:=P128) (a:=4050) (b:=4450) hcert.p128 (by decide))
    (Chart.clip (P:=P129) (a:=4050) (b:=4450) hcert.p129 (by decide))))
    (Chart.split_ξ (x:=8200) (Chart.split_ξ (x:=7800) (Chart.clip (P:=P130) (a:=4050) (b:=4450) hcert.p130 (by decide))
    (Chart.leaf (P:=P133) hcert.p133))
    (Chart.split_ξ (x:=8600) (Chart.leaf (P:=P134) hcert.p134)
    (Chart.clip (P:=P135) (a:=4050) (b:=4450) hcert.p135 (by decide))))))
  have col011 : chart.covered 10000 4450 4650 0 10000 :=
    (Chart.split_ξ (x:=6050) (Chart.split_ξ (x:=3500) (Chart.split_ξ (x:=1350) (Chart.clip (P:=P136) (a:=4450) (b:=4650) hcert.p136 (by decide))
    (Chart.split_ξ (x:=2550) (Chart.clip (P:=P137) (a:=4450) (b:=4650) hcert.p137 (by decide))
    (Chart.clip (P:=P138) (a:=4450) (b:=4650) hcert.p138 (by decide))))
    (Chart.split_ξ (x:=4840) (Chart.split_ξ (x:=4250) (Chart.clip (P:=P139) (a:=4450) (b:=4650) hcert.p139 (by decide))
    (Chart.clip (P:=P140) (a:=4450) (b:=4650) hcert.p140 (by decide)))
    (Chart.split_ξ (x:=5400) (Chart.clip (P:=P141) (a:=4450) (b:=4650) hcert.p141 (by decide))
    (Chart.clip (P:=P142) (a:=4450) (b:=4650) hcert.p142 (by decide)))))
    (Chart.split_ξ (x:=7800) (Chart.split_ξ (x:=6650) (Chart.clip (P:=P143) (a:=4450) (b:=4650) hcert.p143 (by decide))
    (Chart.split_ξ (x:=7140) (Chart.clip (P:=P144) (a:=4450) (b:=4650) hcert.p144 (by decide))
    (Chart.clip (P:=P145) (a:=4450) (b:=4650) hcert.p145 (by decide))))
    (Chart.split_ξ (x:=8200) (Chart.split_ξ (x:=8000) (Chart.leaf (P:=P146) hcert.p146)
    (Chart.leaf (P:=P147) hcert.p147))
    (Chart.split_ξ (x:=8600) (Chart.clip (P:=P150) (a:=4450) (b:=4650) hcert.p150 (by decide))
    (Chart.clip (P:=P156) (a:=4450) (b:=4650) hcert.p156 (by decide))))))
  have col012 : chart.covered 10000 4650 4850 0 10000 :=
    (Chart.split_ξ (x:=6050) (Chart.split_ξ (x:=3500) (Chart.split_ξ (x:=1350) (Chart.clip (P:=P136) (a:=4650) (b:=4850) hcert.p136 (by decide))
    (Chart.split_ξ (x:=2550) (Chart.clip (P:=P137) (a:=4650) (b:=4850) hcert.p137 (by decide))
    (Chart.clip (P:=P138) (a:=4650) (b:=4850) hcert.p138 (by decide))))
    (Chart.split_ξ (x:=4840) (Chart.split_ξ (x:=4250) (Chart.clip (P:=P139) (a:=4650) (b:=4850) hcert.p139 (by decide))
    (Chart.clip (P:=P140) (a:=4650) (b:=4850) hcert.p140 (by decide)))
    (Chart.split_ξ (x:=5400) (Chart.clip (P:=P141) (a:=4650) (b:=4850) hcert.p141 (by decide))
    (Chart.clip (P:=P142) (a:=4650) (b:=4850) hcert.p142 (by decide)))))
    (Chart.split_ξ (x:=7800) (Chart.split_ξ (x:=6650) (Chart.clip (P:=P143) (a:=4650) (b:=4850) hcert.p143 (by decide))
    (Chart.split_ξ (x:=7140) (Chart.clip (P:=P144) (a:=4650) (b:=4850) hcert.p144 (by decide))
    (Chart.clip (P:=P145) (a:=4650) (b:=4850) hcert.p145 (by decide))))
    (Chart.split_ξ (x:=8200) (Chart.split_ξ (x:=8000) (Chart.leaf (P:=P148) hcert.p148)
    (Chart.leaf (P:=P149) hcert.p149))
    (Chart.split_ξ (x:=8600) (Chart.clip (P:=P150) (a:=4650) (b:=4850) hcert.p150 (by decide))
    (Chart.clip (P:=P156) (a:=4650) (b:=4850) hcert.p156 (by decide))))))
  have col013 : chart.covered 10000 4850 5050 0 10000 :=
    (Chart.split_ξ (x:=6050) (Chart.split_ξ (x:=3500) (Chart.split_ξ (x:=1350) (Chart.clip (P:=P136) (a:=4850) (b:=5050) hcert.p136 (by decide))
    (Chart.split_ξ (x:=2550) (Chart.clip (P:=P137) (a:=4850) (b:=5050) hcert.p137 (by decide))
    (Chart.clip (P:=P138) (a:=4850) (b:=5050) hcert.p138 (by decide))))
    (Chart.split_ξ (x:=4840) (Chart.split_ξ (x:=4250) (Chart.clip (P:=P139) (a:=4850) (b:=5050) hcert.p139 (by decide))
    (Chart.clip (P:=P140) (a:=4850) (b:=5050) hcert.p140 (by decide)))
    (Chart.split_ξ (x:=5400) (Chart.clip (P:=P141) (a:=4850) (b:=5050) hcert.p141 (by decide))
    (Chart.clip (P:=P142) (a:=4850) (b:=5050) hcert.p142 (by decide)))))
    (Chart.split_ξ (x:=7800) (Chart.split_ξ (x:=6650) (Chart.clip (P:=P143) (a:=4850) (b:=5050) hcert.p143 (by decide))
    (Chart.split_ξ (x:=7140) (Chart.clip (P:=P144) (a:=4850) (b:=5050) hcert.p144 (by decide))
    (Chart.clip (P:=P145) (a:=4850) (b:=5050) hcert.p145 (by decide))))
    (Chart.split_ξ (x:=8200) (Chart.split_ξ (x:=8000) (Chart.leaf (P:=P151) hcert.p151)
    (Chart.leaf (P:=P152) hcert.p152))
    (Chart.split_ξ (x:=8600) (Chart.clip (P:=P155) (a:=4850) (b:=5050) hcert.p155 (by decide))
    (Chart.clip (P:=P156) (a:=4850) (b:=5050) hcert.p156 (by decide))))))
  have col014 : chart.covered 10000 5050 5250 0 10000 :=
    (Chart.split_ξ (x:=6050) (Chart.split_ξ (x:=3500) (Chart.split_ξ (x:=1350) (Chart.clip (P:=P136) (a:=5050) (b:=5250) hcert.p136 (by decide))
    (Chart.split_ξ (x:=2550) (Chart.clip (P:=P137) (a:=5050) (b:=5250) hcert.p137 (by decide))
    (Chart.clip (P:=P138) (a:=5050) (b:=5250) hcert.p138 (by decide))))
    (Chart.split_ξ (x:=4840) (Chart.split_ξ (x:=4250) (Chart.clip (P:=P139) (a:=5050) (b:=5250) hcert.p139 (by decide))
    (Chart.clip (P:=P140) (a:=5050) (b:=5250) hcert.p140 (by decide)))
    (Chart.split_ξ (x:=5400) (Chart.clip (P:=P141) (a:=5050) (b:=5250) hcert.p141 (by decide))
    (Chart.clip (P:=P142) (a:=5050) (b:=5250) hcert.p142 (by decide)))))
    (Chart.split_ξ (x:=7800) (Chart.split_ξ (x:=6650) (Chart.clip (P:=P143) (a:=5050) (b:=5250) hcert.p143 (by decide))
    (Chart.split_ξ (x:=7140) (Chart.clip (P:=P144) (a:=5050) (b:=5250) hcert.p144 (by decide))
    (Chart.clip (P:=P145) (a:=5050) (b:=5250) hcert.p145 (by decide))))
    (Chart.split_ξ (x:=8200) (Chart.split_ξ (x:=8000) (Chart.leaf (P:=P153) hcert.p153)
    (Chart.leaf (P:=P154) hcert.p154))
    (Chart.split_ξ (x:=8600) (Chart.clip (P:=P155) (a:=5050) (b:=5250) hcert.p155 (by decide))
    (Chart.clip (P:=P156) (a:=5050) (b:=5250) hcert.p156 (by decide))))))
  have col015 : chart.covered 10000 5250 5437 0 10000 :=
    (Chart.split_ξ (x:=6050) (Chart.split_ξ (x:=3500) (Chart.split_ξ (x:=1350) (Chart.clip (P:=P157) (a:=5250) (b:=5437) hcert.p157 (by decide))
    (Chart.split_ξ (x:=2550) (Chart.clip (P:=P158) (a:=5250) (b:=5437) hcert.p158 (by decide))
    (Chart.clip (P:=P159) (a:=5250) (b:=5437) hcert.p159 (by decide))))
    (Chart.split_ξ (x:=4840) (Chart.split_ξ (x:=4250) (Chart.clip (P:=P160) (a:=5250) (b:=5437) hcert.p160 (by decide))
    (Chart.clip (P:=P161) (a:=5250) (b:=5437) hcert.p161 (by decide)))
    (Chart.split_ξ (x:=5400) (Chart.clip (P:=P162) (a:=5250) (b:=5437) hcert.p162 (by decide))
    (Chart.clip (P:=P163) (a:=5250) (b:=5437) hcert.p163 (by decide)))))
    (Chart.split_ξ (x:=7800) (Chart.split_ξ (x:=6650) (Chart.clip (P:=P164) (a:=5250) (b:=5437) hcert.p164 (by decide))
    (Chart.split_ξ (x:=7140) (Chart.clip (P:=P165) (a:=5250) (b:=5437) hcert.p165 (by decide))
    (Chart.clip (P:=P166) (a:=5250) (b:=5437) hcert.p166 (by decide))))
    (Chart.split_ξ (x:=8200) (Chart.split_ξ (x:=8000) (Chart.leaf (P:=P169) hcert.p169)
    (Chart.leaf (P:=P170) hcert.p170))
    (Chart.split_ξ (x:=8600) (Chart.clip (P:=P173) (a:=5250) (b:=5437) hcert.p173 (by decide))
    (Chart.clip (P:=P175) (a:=5250) (b:=5437) hcert.p175 (by decide))))))
  have col016 : chart.covered 10000 5437 5625 0 10000 :=
    (Chart.split_ξ (x:=6050) (Chart.split_ξ (x:=3500) (Chart.split_ξ (x:=1350) (Chart.clip (P:=P157) (a:=5437) (b:=5625) hcert.p157 (by decide))
    (Chart.split_ξ (x:=2550) (Chart.clip (P:=P158) (a:=5437) (b:=5625) hcert.p158 (by decide))
    (Chart.clip (P:=P159) (a:=5437) (b:=5625) hcert.p159 (by decide))))
    (Chart.split_ξ (x:=4840) (Chart.split_ξ (x:=4250) (Chart.clip (P:=P160) (a:=5437) (b:=5625) hcert.p160 (by decide))
    (Chart.clip (P:=P161) (a:=5437) (b:=5625) hcert.p161 (by decide)))
    (Chart.split_ξ (x:=5400) (Chart.clip (P:=P162) (a:=5437) (b:=5625) hcert.p162 (by decide))
    (Chart.clip (P:=P163) (a:=5437) (b:=5625) hcert.p163 (by decide)))))
    (Chart.split_ξ (x:=7800) (Chart.split_ξ (x:=6650) (Chart.clip (P:=P164) (a:=5437) (b:=5625) hcert.p164 (by decide))
    (Chart.split_ξ (x:=7140) (Chart.clip (P:=P165) (a:=5437) (b:=5625) hcert.p165 (by decide))
    (Chart.clip (P:=P166) (a:=5437) (b:=5625) hcert.p166 (by decide))))
    (Chart.split_ξ (x:=8200) (Chart.split_ξ (x:=8000) (Chart.leaf (P:=P171) hcert.p171)
    (Chart.leaf (P:=P172) hcert.p172))
    (Chart.split_ξ (x:=8600) (Chart.clip (P:=P173) (a:=5437) (b:=5625) hcert.p173 (by decide))
    (Chart.clip (P:=P175) (a:=5437) (b:=5625) hcert.p175 (by decide))))))
  have col017 : chart.covered 10000 5625 6000 0 10000 :=
    (Chart.split_ξ (x:=5400) (Chart.split_ξ (x:=3500) (Chart.split_ξ (x:=1350) (Chart.clip (P:=P157) (a:=5625) (b:=6000) hcert.p157 (by decide))
    (Chart.split_ξ (x:=2550) (Chart.clip (P:=P158) (a:=5625) (b:=6000) hcert.p158 (by decide))
    (Chart.clip (P:=P159) (a:=5625) (b:=6000) hcert.p159 (by decide))))
    (Chart.split_ξ (x:=4250) (Chart.clip (P:=P160) (a:=5625) (b:=6000) hcert.p160 (by decide))
    (Chart.split_ξ (x:=4840) (Chart.clip (P:=P161) (a:=5625) (b:=6000) hcert.p161 (by decide))
    (Chart.clip (P:=P162) (a:=5625) (b:=6000) hcert.p162 (by decide)))))
    (Chart.split_ξ (x:=7140) (Chart.split_ξ (x:=6050) (Chart.clip (P:=P163) (a:=5625) (b:=6000) hcert.p163 (by decide))
    (Chart.split_ξ (x:=6650) (Chart.clip (P:=P164) (a:=5625) (b:=6000) hcert.p164 (by decide))
    (Chart.clip (P:=P165) (a:=5625) (b:=6000) hcert.p165 (by decide))))
    (Chart.split_ξ (x:=7800) (Chart.split_ξ (x:=7470) (Chart.leaf (P:=P167) hcert.p167)
    (Chart.leaf (P:=P168) hcert.p168))
    (Chart.split_ξ (x:=8600) (Chart.leaf (P:=P174) hcert.p174)
    (Chart.clip (P:=P175) (a:=5625) (b:=6000) hcert.p175 (by decide))))))
  have col018 : chart.covered 10000 6000 6350 0 10000 :=
    (Chart.split_ξ (x:=5400) (Chart.split_ξ (x:=3500) (Chart.split_ξ (x:=1350) (Chart.clip (P:=P176) (a:=6000) (b:=6350) hcert.p176 (by decide))
    (Chart.split_ξ (x:=2550) (Chart.clip (P:=P177) (a:=6000) (b:=6350) hcert.p177 (by decide))
    (Chart.clip (P:=P178) (a:=6000) (b:=6350) hcert.p178 (by decide))))
    (Chart.split_ξ (x:=4250) (Chart.clip (P:=P179) (a:=6000) (b:=6350) hcert.p179 (by decide))
    (Chart.split_ξ (x:=4840) (Chart.clip (P:=P180) (a:=6000) (b:=6350) hcert.p180 (by decide))
    (Chart.clip (P:=P181) (a:=6000) (b:=6350) hcert.p181 (by decide)))))
    (Chart.split_ξ (x:=7140) (Chart.split_ξ (x:=6050) (Chart.clip (P:=P182) (a:=6000) (b:=6350) hcert.p182 (by decide))
    (Chart.split_ξ (x:=6650) (Chart.clip (P:=P183) (a:=6000) (b:=6350) hcert.p183 (by decide))
    (Chart.clip (P:=P184) (a:=6000) (b:=6350) hcert.p184 (by decide))))
    (Chart.split_ξ (x:=7800) (Chart.split_ξ (x:=7470) (Chart.leaf (P:=P185) hcert.p185)
    (Chart.leaf (P:=P186) hcert.p186))
    (Chart.split_ξ (x:=8600) (Chart.clip (P:=P190) (a:=6000) (b:=6350) hcert.p190 (by decide))
    (Chart.clip (P:=P191) (a:=6000) (b:=6350) hcert.p191 (by decide))))))
  have col019 : chart.covered 10000 6350 6525 0 10000 :=
    (Chart.split_ξ (x:=5400) (Chart.split_ξ (x:=3500) (Chart.split_ξ (x:=1350) (Chart.clip (P:=P176) (a:=6350) (b:=6525) hcert.p176 (by decide))
    (Chart.split_ξ (x:=2550) (Chart.clip (P:=P177) (a:=6350) (b:=6525) hcert.p177 (by decide))
    (Chart.clip (P:=P178) (a:=6350) (b:=6525) hcert.p178 (by decide))))
    (Chart.split_ξ (x:=4250) (Chart.clip (P:=P179) (a:=6350) (b:=6525) hcert.p179 (by decide))
    (Chart.split_ξ (x:=4840) (Chart.clip (P:=P180) (a:=6350) (b:=6525) hcert.p180 (by decide))
    (Chart.clip (P:=P181) (a:=6350) (b:=6525) hcert.p181 (by decide)))))
    (Chart.split_ξ (x:=7140) (Chart.split_ξ (x:=6050) (Chart.clip (P:=P182) (a:=6350) (b:=6525) hcert.p182 (by decide))
    (Chart.split_ξ (x:=6650) (Chart.clip (P:=P183) (a:=6350) (b:=6525) hcert.p183 (by decide))
    (Chart.clip (P:=P184) (a:=6350) (b:=6525) hcert.p184 (by decide))))
    (Chart.split_ξ (x:=7800) (Chart.split_ξ (x:=7470) (Chart.clip (P:=P187) (a:=6350) (b:=6525) hcert.p187 (by decide))
    (Chart.leaf (P:=P188) hcert.p188))
    (Chart.split_ξ (x:=8600) (Chart.clip (P:=P190) (a:=6350) (b:=6525) hcert.p190 (by decide))
    (Chart.clip (P:=P191) (a:=6350) (b:=6525) hcert.p191 (by decide))))))
  have col020 : chart.covered 10000 6525 6700 0 10000 :=
    (Chart.split_ξ (x:=5400) (Chart.split_ξ (x:=3500) (Chart.split_ξ (x:=1350) (Chart.clip (P:=P176) (a:=6525) (b:=6700) hcert.p176 (by decide))
    (Chart.split_ξ (x:=2550) (Chart.clip (P:=P177) (a:=6525) (b:=6700) hcert.p177 (by decide))
    (Chart.clip (P:=P178) (a:=6525) (b:=6700) hcert.p178 (by decide))))
    (Chart.split_ξ (x:=4250) (Chart.clip (P:=P179) (a:=6525) (b:=6700) hcert.p179 (by decide))
    (Chart.split_ξ (x:=4840) (Chart.clip (P:=P180) (a:=6525) (b:=6700) hcert.p180 (by decide))
    (Chart.clip (P:=P181) (a:=6525) (b:=6700) hcert.p181 (by decide)))))
    (Chart.split_ξ (x:=7140) (Chart.split_ξ (x:=6050) (Chart.clip (P:=P182) (a:=6525) (b:=6700) hcert.p182 (by decide))
    (Chart.split_ξ (x:=6650) (Chart.clip (P:=P183) (a:=6525) (b:=6700) hcert.p183 (by decide))
    (Chart.clip (P:=P184) (a:=6525) (b:=6700) hcert.p184 (by decide))))
    (Chart.split_ξ (x:=7800) (Chart.split_ξ (x:=7470) (Chart.clip (P:=P187) (a:=6525) (b:=6700) hcert.p187 (by decide))
    (Chart.leaf (P:=P189) hcert.p189))
    (Chart.split_ξ (x:=8600) (Chart.clip (P:=P190) (a:=6525) (b:=6700) hcert.p190 (by decide))
    (Chart.clip (P:=P191) (a:=6525) (b:=6700) hcert.p191 (by decide))))))
  have col021 : chart.covered 10000 6700 6862 0 10000 :=
    (Chart.split_ξ (x:=5400) (Chart.split_ξ (x:=3500) (Chart.split_ξ (x:=1350) (Chart.clip (P:=P192) (a:=6700) (b:=6862) hcert.p192 (by decide))
    (Chart.split_ξ (x:=2550) (Chart.clip (P:=P193) (a:=6700) (b:=6862) hcert.p193 (by decide))
    (Chart.clip (P:=P194) (a:=6700) (b:=6862) hcert.p194 (by decide))))
    (Chart.split_ξ (x:=4250) (Chart.clip (P:=P195) (a:=6700) (b:=6862) hcert.p195 (by decide))
    (Chart.split_ξ (x:=4840) (Chart.clip (P:=P196) (a:=6700) (b:=6862) hcert.p196 (by decide))
    (Chart.clip (P:=P197) (a:=6700) (b:=6862) hcert.p197 (by decide)))))
    (Chart.split_ξ (x:=7140) (Chart.split_ξ (x:=6050) (Chart.clip (P:=P198) (a:=6700) (b:=6862) hcert.p198 (by decide))
    (Chart.split_ξ (x:=6650) (Chart.clip (P:=P199) (a:=6700) (b:=6862) hcert.p199 (by decide))
    (Chart.clip (P:=P200) (a:=6700) (b:=6862) hcert.p200 (by decide))))
    (Chart.split_ξ (x:=7800) (Chart.split_ξ (x:=7470) (Chart.leaf (P:=P201) hcert.p201)
    (Chart.clip (P:=P203) (a:=6700) (b:=6862) hcert.p203 (by decide)))
    (Chart.split_ξ (x:=8600) (Chart.clip (P:=P205) (a:=6700) (b:=6862) hcert.p205 (by decide))
    (Chart.clip (P:=P206) (a:=6700) (b:=6862) hcert.p206 (by decide))))))
  have col022 : chart.covered 10000 6862 7025 0 10000 :=
    (Chart.split_ξ (x:=5400) (Chart.split_ξ (x:=3500) (Chart.split_ξ (x:=1350) (Chart.clip (P:=P192) (a:=6862) (b:=7025) hcert.p192 (by decide))
    (Chart.split_ξ (x:=2550) (Chart.clip (P:=P193) (a:=6862) (b:=7025) hcert.p193 (by decide))
    (Chart.clip (P:=P194) (a:=6862) (b:=7025) hcert.p194 (by decide))))
    (Chart.split_ξ (x:=4250) (Chart.clip (P:=P195) (a:=6862) (b:=7025) hcert.p195 (by decide))
    (Chart.split_ξ (x:=4840) (Chart.clip (P:=P196) (a:=6862) (b:=7025) hcert.p196 (by decide))
    (Chart.clip (P:=P197) (a:=6862) (b:=7025) hcert.p197 (by decide)))))
    (Chart.split_ξ (x:=7140) (Chart.split_ξ (x:=6050) (Chart.clip (P:=P198) (a:=6862) (b:=7025) hcert.p198 (by decide))
    (Chart.split_ξ (x:=6650) (Chart.clip (P:=P199) (a:=6862) (b:=7025) hcert.p199 (by decide))
    (Chart.clip (P:=P200) (a:=6862) (b:=7025) hcert.p200 (by decide))))
    (Chart.split_ξ (x:=7800) (Chart.split_ξ (x:=7470) (Chart.leaf (P:=P202) hcert.p202)
    (Chart.clip (P:=P203) (a:=6862) (b:=7025) hcert.p203 (by decide)))
    (Chart.split_ξ (x:=8600) (Chart.clip (P:=P205) (a:=6862) (b:=7025) hcert.p205 (by decide))
    (Chart.clip (P:=P206) (a:=6862) (b:=7025) hcert.p206 (by decide))))))
  have col023 : chart.covered 10000 7025 7350 0 10000 :=
    (Chart.split_ξ (x:=5400) (Chart.split_ξ (x:=3500) (Chart.split_ξ (x:=1350) (Chart.clip (P:=P192) (a:=7025) (b:=7350) hcert.p192 (by decide))
    (Chart.split_ξ (x:=2550) (Chart.clip (P:=P193) (a:=7025) (b:=7350) hcert.p193 (by decide))
    (Chart.clip (P:=P194) (a:=7025) (b:=7350) hcert.p194 (by decide))))
    (Chart.split_ξ (x:=4250) (Chart.clip (P:=P195) (a:=7025) (b:=7350) hcert.p195 (by decide))
    (Chart.split_ξ (x:=4840) (Chart.clip (P:=P196) (a:=7025) (b:=7350) hcert.p196 (by decide))
    (Chart.clip (P:=P197) (a:=7025) (b:=7350) hcert.p197 (by decide)))))
    (Chart.split_ξ (x:=7140) (Chart.split_ξ (x:=6050) (Chart.clip (P:=P198) (a:=7025) (b:=7350) hcert.p198 (by decide))
    (Chart.split_ξ (x:=6650) (Chart.clip (P:=P199) (a:=7025) (b:=7350) hcert.p199 (by decide))
    (Chart.clip (P:=P200) (a:=7025) (b:=7350) hcert.p200 (by decide))))
    (Chart.split_ξ (x:=7800) (Chart.leaf (P:=P204) hcert.p204)
    (Chart.split_ξ (x:=8600) (Chart.clip (P:=P205) (a:=7025) (b:=7350) hcert.p205 (by decide))
    (Chart.clip (P:=P206) (a:=7025) (b:=7350) hcert.p206 (by decide))))))
  have col024 : chart.covered 10000 7350 7900 0 10000 :=
    (Chart.split_ξ (x:=4840) (Chart.split_ξ (x:=2550) (Chart.split_ξ (x:=675) (Chart.leaf (P:=P207) hcert.p207)
    (Chart.split_ξ (x:=1350) (Chart.leaf (P:=P208) hcert.p208)
    (Chart.leaf (P:=P209) hcert.p209)))
    (Chart.split_ξ (x:=3500) (Chart.leaf (P:=P210) hcert.p210)
    (Chart.split_ξ (x:=4250) (Chart.leaf (P:=P211) hcert.p211)
    (Chart.leaf (P:=P212) hcert.p212))))
    (Chart.split_ξ (x:=6650) (Chart.split_ξ (x:=5400) (Chart.leaf (P:=P213) hcert.p213)
    (Chart.split_ξ (x:=6050) (Chart.leaf (P:=P214) hcert.p214)
    (Chart.leaf (P:=P215) hcert.p215)))
    (Chart.split_ξ (x:=7800) (Chart.split_ξ (x:=7140) (Chart.leaf (P:=P216) hcert.p216)
    (Chart.leaf (P:=P217) hcert.p217))
    (Chart.split_ξ (x:=8600) (Chart.leaf (P:=P218) hcert.p218)
    (Chart.leaf (P:=P219) hcert.p219)))))
  have col025 : chart.covered 10000 7900 8400 0 10000 :=
    (Chart.split_ξ (x:=4840) (Chart.split_ξ (x:=2550) (Chart.split_ξ (x:=675) (Chart.leaf (P:=P220) hcert.p220)
    (Chart.split_ξ (x:=1350) (Chart.leaf (P:=P221) hcert.p221)
    (Chart.leaf (P:=P222) hcert.p222)))
    (Chart.split_ξ (x:=3500) (Chart.leaf (P:=P223) hcert.p223)
    (Chart.split_ξ (x:=4250) (Chart.leaf (P:=P224) hcert.p224)
    (Chart.leaf (P:=P225) hcert.p225))))
    (Chart.split_ξ (x:=6650) (Chart.split_ξ (x:=5400) (Chart.leaf (P:=P226) hcert.p226)
    (Chart.split_ξ (x:=6050) (Chart.leaf (P:=P227) hcert.p227)
    (Chart.leaf (P:=P228) hcert.p228)))
    (Chart.split_ξ (x:=7800) (Chart.split_ξ (x:=7140) (Chart.leaf (P:=P229) hcert.p229)
    (Chart.leaf (P:=P230) hcert.p230))
    (Chart.split_ξ (x:=8600) (Chart.leaf (P:=P231) hcert.p231)
    (Chart.leaf (P:=P232) hcert.p232)))))
  have col026 : chart.covered 10000 8400 8850 0 10000 :=
    (Chart.split_ξ (x:=5400) (Chart.split_ξ (x:=3500) (Chart.split_ξ (x:=1350) (Chart.leaf (P:=P233) hcert.p233)
    (Chart.split_ξ (x:=2550) (Chart.leaf (P:=P234) hcert.p234)
    (Chart.leaf (P:=P235) hcert.p235)))
    (Chart.split_ξ (x:=4250) (Chart.leaf (P:=P236) hcert.p236)
    (Chart.split_ξ (x:=4840) (Chart.leaf (P:=P237) hcert.p237)
    (Chart.leaf (P:=P238) hcert.p238))))
    (Chart.split_ξ (x:=7140) (Chart.split_ξ (x:=6050) (Chart.leaf (P:=P239) hcert.p239)
    (Chart.split_ξ (x:=6650) (Chart.leaf (P:=P240) hcert.p240)
    (Chart.leaf (P:=P241) hcert.p241)))
    (Chart.split_ξ (x:=7800) (Chart.leaf (P:=P242) hcert.p242)
    (Chart.split_ξ (x:=8600) (Chart.leaf (P:=P243) hcert.p243)
    (Chart.leaf (P:=P244) hcert.p244)))))
  have col027 : chart.covered 10000 8850 9240 0 10000 :=
    (Chart.split_ξ (x:=5400) (Chart.split_ξ (x:=3500) (Chart.split_ξ (x:=1350) (Chart.leaf (P:=P245) hcert.p245)
    (Chart.split_ξ (x:=2550) (Chart.leaf (P:=P246) hcert.p246)
    (Chart.leaf (P:=P247) hcert.p247)))
    (Chart.split_ξ (x:=4250) (Chart.leaf (P:=P248) hcert.p248)
    (Chart.split_ξ (x:=4840) (Chart.leaf (P:=P249) hcert.p249)
    (Chart.leaf (P:=P250) hcert.p250))))
    (Chart.split_ξ (x:=7140) (Chart.split_ξ (x:=6050) (Chart.leaf (P:=P251) hcert.p251)
    (Chart.split_ξ (x:=6650) (Chart.leaf (P:=P252) hcert.p252)
    (Chart.leaf (P:=P253) hcert.p253)))
    (Chart.split_ξ (x:=7800) (Chart.leaf (P:=P254) hcert.p254)
    (Chart.split_ξ (x:=8600) (Chart.leaf (P:=P255) hcert.p255)
    (Chart.leaf (P:=P256) hcert.p256)))))
  have col028 : chart.covered 10000 9240 9560 0 10000 :=
    (Chart.split_ξ (x:=5400) (Chart.split_ξ (x:=3500) (Chart.split_ξ (x:=1350) (Chart.leaf (P:=P257) hcert.p257)
    (Chart.split_ξ (x:=2550) (Chart.leaf (P:=P258) hcert.p258)
    (Chart.leaf (P:=P259) hcert.p259)))
    (Chart.split_ξ (x:=4250) (Chart.leaf (P:=P260) hcert.p260)
    (Chart.split_ξ (x:=4840) (Chart.leaf (P:=P261) hcert.p261)
    (Chart.leaf (P:=P262) hcert.p262))))
    (Chart.split_ξ (x:=7140) (Chart.split_ξ (x:=6050) (Chart.leaf (P:=P263) hcert.p263)
    (Chart.split_ξ (x:=6650) (Chart.leaf (P:=P264) hcert.p264)
    (Chart.leaf (P:=P265) hcert.p265)))
    (Chart.split_ξ (x:=7800) (Chart.leaf (P:=P266) hcert.p266)
    (Chart.split_ξ (x:=8600) (Chart.leaf (P:=P267) hcert.p267)
    (Chart.leaf (P:=P268) hcert.p268)))))
  have col029 : chart.covered 10000 9560 9800 0 10000 :=
    (Chart.split_ξ (x:=5400) (Chart.split_ξ (x:=3500) (Chart.split_ξ (x:=1350) (Chart.leaf (P:=P269) hcert.p269)
    (Chart.split_ξ (x:=2550) (Chart.leaf (P:=P270) hcert.p270)
    (Chart.leaf (P:=P271) hcert.p271)))
    (Chart.split_ξ (x:=4250) (Chart.leaf (P:=P272) hcert.p272)
    (Chart.split_ξ (x:=4840) (Chart.leaf (P:=P273) hcert.p273)
    (Chart.leaf (P:=P274) hcert.p274))))
    (Chart.split_ξ (x:=7140) (Chart.split_ξ (x:=6050) (Chart.leaf (P:=P275) hcert.p275)
    (Chart.split_ξ (x:=6650) (Chart.leaf (P:=P276) hcert.p276)
    (Chart.leaf (P:=P277) hcert.p277)))
    (Chart.split_ξ (x:=7800) (Chart.leaf (P:=P278) hcert.p278)
    (Chart.split_ξ (x:=8600) (Chart.leaf (P:=P279) hcert.p279)
    (Chart.leaf (P:=P280) hcert.p280)))))
  have col030 : chart.covered 10000 9800 9930 0 10000 :=
    (Chart.split_ξ (x:=5400) (Chart.split_ξ (x:=3500) (Chart.split_ξ (x:=1350) (Chart.leaf (P:=P281) hcert.p281)
    (Chart.split_ξ (x:=2550) (Chart.leaf (P:=P282) hcert.p282)
    (Chart.leaf (P:=P283) hcert.p283)))
    (Chart.split_ξ (x:=4250) (Chart.leaf (P:=P284) hcert.p284)
    (Chart.split_ξ (x:=4840) (Chart.leaf (P:=P285) hcert.p285)
    (Chart.leaf (P:=P286) hcert.p286))))
    (Chart.split_ξ (x:=7140) (Chart.split_ξ (x:=6050) (Chart.leaf (P:=P287) hcert.p287)
    (Chart.split_ξ (x:=6650) (Chart.leaf (P:=P288) hcert.p288)
    (Chart.leaf (P:=P289) hcert.p289)))
    (Chart.split_ξ (x:=7800) (Chart.leaf (P:=P290) hcert.p290)
    (Chart.split_ξ (x:=8600) (Chart.leaf (P:=P291) hcert.p291)
    (Chart.leaf (P:=P292) hcert.p292)))))
  have col031 : chart.covered 10000 9930 10000 0 10000 :=
    (Chart.split_ξ (x:=5400) (Chart.split_ξ (x:=3500) (Chart.split_ξ (x:=1350) (Chart.leaf (P:=P293) hcert.p293)
    (Chart.split_ξ (x:=2550) (Chart.leaf (P:=P294) hcert.p294)
    (Chart.leaf (P:=P295) hcert.p295)))
    (Chart.split_ξ (x:=4250) (Chart.leaf (P:=P296) hcert.p296)
    (Chart.split_ξ (x:=4840) (Chart.leaf (P:=P297) hcert.p297)
    (Chart.leaf (P:=P298) hcert.p298))))
    (Chart.split_ξ (x:=7140) (Chart.split_ξ (x:=6050) (Chart.leaf (P:=P299) hcert.p299)
    (Chart.split_ξ (x:=6650) (Chart.leaf (P:=P300) hcert.p300)
    (Chart.leaf (P:=P301) hcert.p301)))
    (Chart.split_ξ (x:=7800) (Chart.leaf (P:=P302) hcert.p302)
    (Chart.split_ξ (x:=8600) (Chart.leaf (P:=P303) hcert.p303)
    (Chart.leaf (P:=P304) hcert.p304)))))
  have all_boxes : chart.covered 10000 0 10000 0 10000 :=
    (Chart.split_u (x:=5437) (Chart.split_u (x:=3250) (Chart.split_u (x:=1040) (Chart.split_u (x:=340) (Chart.split_u (x:=140) col000
    col001)
    (Chart.split_u (x:=640) col002
    col003))
    (Chart.split_u (x:=2100) (Chart.split_u (x:=1500) col004
    col005)
    (Chart.split_u (x:=2850) col006
    col007)))
    (Chart.split_u (x:=4650) (Chart.split_u (x:=4050) (Chart.split_u (x:=3650) col008
    col009)
    (Chart.split_u (x:=4450) col010
    col011))
    (Chart.split_u (x:=5050) (Chart.split_u (x:=4850) col012
    col013)
    (Chart.split_u (x:=5250) col014
    col015))))
    (Chart.split_u (x:=7350) (Chart.split_u (x:=6525) (Chart.split_u (x:=6000) (Chart.split_u (x:=5625) col016
    col017)
    (Chart.split_u (x:=6350) col018
    col019))
    (Chart.split_u (x:=6862) (Chart.split_u (x:=6700) col020
    col021)
    (Chart.split_u (x:=7025) col022
    col023)))
    (Chart.split_u (x:=9240) (Chart.split_u (x:=8400) (Chart.split_u (x:=7900) col024
    col025)
    (Chart.split_u (x:=8850) col026
    col027))
    (Chart.split_u (x:=9800) (Chart.split_u (x:=9560) col028
    col029)
    (Chart.split_u (x:=9930) col030
    col031)))))
  exact Chart.finish all_boxes (by decide)

end Spencer.Empirical.A269956
