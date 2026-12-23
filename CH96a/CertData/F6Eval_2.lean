/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Original Lean 4 formalization code and newly synthesized certificate entries are
released under the MIT license (see LICENSE). Adapted order-6 basis graph indexing
and flag-algebra certificate structures/tables from Chucheng Xiang ([Xia2026b])
are subject to CC-BY-4.0 attribution terms (see THIRD_PARTY_NOTICES.md and ATTRIBUTION.md).
-/
module

public import CH96a.CertData.F6EvalCore

@[expose] public section

namespace CH96a.CertData

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private def dw_2_0 : List DelWit6 := [⟨11641388,11640876,11636771,11044871,11044359,9244673⟩, ⟨11641389,11640877,11636772,11145249,11044359,9244673⟩, ⟨11641390,11640878,11636773,11604002,11044359,9244673⟩, ⟨11641391,11640879,11636774,11044871,11112481,9244673⟩]
private theorem dw_len_2_0 : dw_2_0.length = 4 := rfl
private theorem f6_ok_2_0 : checkF6List 329 dw_2_0 = true := rfl
private def dw_2_1 : List DelWit6 := [⟨11641392,11640880,11636775,11145249,11112481,9244673⟩, ⟨11641393,11640881,11636776,11604002,11112481,9244673⟩, ⟨11641394,11640882,11636777,11044871,11341858,9244673⟩, ⟨11641395,11640883,11636778,11604002,11341858,9244673⟩]
private theorem dw_len_2_1 : dw_2_1.length = 4 := rfl
private theorem f6_ok_2_1 : checkF6List 333 dw_2_1 = true := rfl
private def dw_2_2 : List DelWit6 := [⟨9745443,9712675,11636771,11604003,10761218,9244674⟩, ⟨9745445,9712677,11636772,11604004,10761218,9244674⟩, ⟨11641396,11640884,11636774,11604003,11305990,9244674⟩, ⟨11641397,11640885,11636775,11604004,11305990,9244674⟩]
private theorem dw_len_2_2 : dw_2_2.length = 4 := rfl
private theorem f6_ok_2_2 : checkF6List 337 dw_2_2 = true := rfl
private def dw_2_3 : List DelWit6 := [⟨9802805,9798709,11636776,11604005,11305990,9244674⟩, ⟨11641398,11640886,11636777,11604003,11305991,9244674⟩, ⟨11641399,11640887,11636778,11604005,11305991,9244674⟩, ⟨9745452,9712684,11407395,11604003,10761218,9244675⟩]
private theorem dw_len_2_3 : dw_2_3.length = 4 := rfl
private theorem f6_ok_2_3 : checkF6List 341 dw_2_3 = true := rfl
private def dw_2_4 : List DelWit6 := [⟨9745454,9712686,11407398,11604004,10761218,9244675⟩, ⟨9745453,9712685,11407401,11604005,10761218,9244675⟩, ⟨9802806,9798710,11407396,11604003,11305990,9244675⟩, ⟨9802807,9798711,11407399,11604004,11305990,9244675⟩]
private theorem dw_len_2_4 : dw_2_4.length = 4 := rfl
private theorem f6_ok_2_4 : checkF6List 345 dw_2_4 = true := rfl
private def dw_2_5 : List DelWit6 := [⟨11641400,11640888,11407397,11604003,11305991,9244675⟩, ⟨11641401,11640889,11407400,11604004,11305991,9244675⟩, ⟨9802809,9798713,11407402,11604005,11305991,9244675⟩, ⟨11641402,11640890,11636774,11604006,11341856,9244674⟩]
private theorem dw_len_2_5 : dw_2_5.length = 4 := rfl
private theorem f6_ok_2_5 : checkF6List 349 dw_2_5 = true := rfl
private def dw_2_6 : List DelWit6 := [⟨11641403,11640891,11636775,11604007,11341856,9244674⟩, ⟨11641404,11640892,11636776,11604008,11341856,9244674⟩, ⟨11641405,11640893,11636777,11604006,11341857,9244674⟩, ⟨11641406,11640894,11636778,11604008,11341857,9244674⟩]
private theorem dw_len_2_6 : dw_2_6.length = 4 := rfl
private theorem f6_ok_2_6 : checkF6List 353 dw_2_6 = true := rfl
private def dw_2_7 : List DelWit6 := [⟨11641407,11640895,11407395,11604006,11044358,9244675⟩, ⟨11641408,11640896,11407398,11604007,11044358,9244675⟩, ⟨11641409,11640897,11407401,11604008,11044358,9244675⟩, ⟨11641410,11640898,11407396,11604006,11341856,9244675⟩]
private theorem dw_len_2_7 : dw_2_7.length = 4 := rfl
private theorem f6_ok_2_7 : checkF6List 357 dw_2_7 = true := rfl
private def dw_2_8 : List DelWit6 := [⟨11641411,11640899,11407399,11604007,11341856,9244675⟩, ⟨11641412,11640900,11407397,11604006,11341857,9244675⟩, ⟨11641413,11640901,11407400,11604007,11341857,9244675⟩, ⟨11641414,11640902,11407402,11604008,11341857,9244675⟩]
private theorem dw_len_2_8 : dw_2_8.length = 4 := rfl
private theorem f6_ok_2_8 : checkF6List 361 dw_2_8 = true := rfl
private def dw_2_9 : List DelWit6 := [⟨11641415,11640903,11636777,11604009,11341858,9244674⟩, ⟨11641416,11640904,11636778,11604010,11341858,9244674⟩, ⟨11641417,11640905,11407395,11604009,11044359,9244675⟩, ⟨11641418,11640906,11407401,11604010,11044359,9244675⟩]
private theorem dw_len_2_9 : dw_2_9.length = 4 := rfl
private theorem f6_ok_2_9 : checkF6List 365 dw_2_9 = true := rfl
private def dw_2_10 : List DelWit6 := [⟨11641419,11640907,11407396,11604009,11112481,9244675⟩, ⟨11641420,11640908,11407397,11604009,11341858,9244675⟩, ⟨11641421,11640909,11407402,11604010,11341858,9244675⟩, ⟨11641422,11640910,11407395,11145251,10761218,9244676⟩]
private theorem dw_len_2_10 : dw_2_10.length = 4 := rfl
private theorem f6_ok_2_10 : checkF6List 369 dw_2_10 = true := rfl
private def dw_2_11 : List DelWit6 := [⟨11641423,11640911,11407398,11145254,10761218,9244676⟩, ⟨11641424,11640912,11407401,11145257,10761218,9244676⟩, ⟨11641425,11640913,11407396,11145251,11305990,9244676⟩, ⟨11641426,11640914,11407399,11145254,11305990,9244676⟩]
private theorem dw_len_2_11 : dw_2_11.length = 4 := rfl
private theorem f6_ok_2_11 : checkF6List 373 dw_2_11 = true := rfl
private def dw_2_12 : List DelWit6 := [⟨11641427,11640915,11407397,11145251,11305991,9244676⟩, ⟨11641428,11640916,11407400,11145254,11305991,9244676⟩, ⟨11641429,11640917,11407402,11145257,11305991,9244676⟩, ⟨11641430,11640918,11407396,11145252,11341856,9244676⟩]
private theorem dw_len_2_12 : dw_2_12.length = 4 := rfl
private theorem f6_ok_2_12 : checkF6List 377 dw_2_12 = true := rfl
private def dw_2_13 : List DelWit6 := [⟨11641431,11640919,11407399,11145255,11341856,9244676⟩, ⟨11641432,11640920,11407397,11145252,11341857,9244676⟩, ⟨11641433,11640921,11407400,11145255,11341857,9244676⟩, ⟨11641434,11640922,11407397,11145253,11341858,9244676⟩]
private theorem dw_len_2_13 : dw_2_13.length = 4 := rfl
private theorem f6_ok_2_13 : checkF6List 381 dw_2_13 = true := rfl
private def dw_2_14 : List DelWit6 := [⟨11641435,11640923,11407400,11145256,11341858,9244676⟩, ⟨11641436,11640924,11407402,11145258,11341858,9244676⟩, ⟨11641437,11640925,11636771,11604003,11341859,9244677⟩, ⟨11641438,11640926,11636772,11604004,11341859,9244677⟩]
private theorem dw_len_2_14 : dw_2_14.length = 4 := rfl
private theorem f6_ok_2_14 : checkF6List 385 dw_2_14 = true := rfl
private def dw_2_15 : List DelWit6 := [⟨11641439,11640927,11636773,11604005,11341859,9244677⟩, ⟨11641440,11640928,11636774,11604003,11341860,9244677⟩, ⟨11641441,11640929,11636775,11604004,11341860,9244677⟩, ⟨11641442,11640930,11636776,11604005,11341860,9244677⟩]
private theorem dw_len_2_15 : dw_2_15.length = 4 := rfl
private theorem f6_ok_2_15 : checkF6List 389 dw_2_15 = true := rfl
private def dw_2_16 : List DelWit6 := [⟨11641443,11640931,11636777,11604003,11341861,9244677⟩, ⟨11641444,11640932,11636778,11604005,11341861,9244677⟩, ⟨11641445,11640933,11636771,11604006,11341862,9244677⟩, ⟨11641446,11640934,11636772,11604007,11341862,9244677⟩]
private theorem dw_len_2_16 : dw_2_16.length = 4 := rfl
private theorem f6_ok_2_16 : checkF6List 393 dw_2_16 = true := rfl
private def dw_2_17 : List DelWit6 := [⟨11641447,11640935,11636773,11604008,11341862,9244677⟩, ⟨11641448,11640936,11636774,11604006,11341863,9244677⟩, ⟨11641449,11640937,11636775,11604007,11341863,9244677⟩, ⟨11641450,11640938,11636776,11604008,11341863,9244677⟩]
private theorem dw_len_2_17 : dw_2_17.length = 4 := rfl
private theorem f6_ok_2_17 : checkF6List 397 dw_2_17 = true := rfl
private def dw_2_18 : List DelWit6 := [⟨11641451,11640939,11636777,11604006,11341864,9244677⟩, ⟨11641452,11640940,11636778,11604008,11341864,9244677⟩, ⟨11641453,11640941,11636771,11604009,11341865,9244677⟩, ⟨11641454,11640942,11636773,11604010,11341865,9244677⟩]
private theorem dw_len_2_18 : dw_2_18.length = 4 := rfl
private theorem f6_ok_2_18 : checkF6List 401 dw_2_18 = true := rfl
private def dw_2_19 : List DelWit6 := [⟨11641455,11640943,11636777,11604009,11341866,9244677⟩, ⟨11641456,11640944,11636778,11604010,11341866,9244677⟩, ⟨11641457,11640875,11636779,11604011,11341867,9244672⟩, ⟨9770574,11640876,11636780,11044872,11044360,9244673⟩]
private theorem dw_len_2_19 : dw_2_19.length = 4 := rfl
private theorem f6_ok_2_19 : checkF6List 405 dw_2_19 = true := rfl
private def dw_2_20 : List DelWit6 := [⟨9770576,11640877,11636781,11059234,11044360,9244673⟩, ⟨9770575,11640878,11636782,11604011,11044360,9244673⟩, ⟨11641458,11640879,11636783,11044872,11055138,9244673⟩, ⟨11641459,11640880,11636784,11059234,11055138,9244673⟩]
private theorem dw_len_2_20 : dw_2_20.length = 4 := rfl
private theorem f6_ok_2_20 : checkF6List 409 dw_2_20 = true := rfl
private def dw_2_21 : List DelWit6 := [⟨11641460,11640881,11636785,11604011,11055138,9244673⟩, ⟨11641461,11640882,11636786,11044872,11341867,9244673⟩, ⟨11641462,11640883,11636787,11604011,11341867,9244673⟩, ⟨9745471,11640884,11636783,11604012,10847239,9244674⟩]
private theorem dw_len_2_21 : dw_2_21.length = 4 := rfl
private theorem f6_ok_2_21 : checkF6List 413 dw_2_21 = true := rfl
private def dw_2_22 : List DelWit6 := [⟨9745473,11640885,11636784,11604013,10847239,9244674⟩, ⟨9745472,9798709,11636785,11604014,10847239,9244674⟩, ⟨9802833,11640886,11636786,11604012,11305992,9244674⟩, ⟨9802834,11640887,11636787,11604014,11305992,9244674⟩]
private theorem dw_len_2_22 : dw_2_22.length = 4 := rfl
private theorem f6_ok_2_22 : checkF6List 417 dw_2_22 = true := rfl
private def dw_2_23 : List DelWit6 := [⟨8827948,9712684,11407404,11604012,10761219,9244675⟩, ⟨8827954,9712686,11407407,11604013,10761219,9244675⟩, ⟨9745481,9798710,11407405,11604012,10847239,9244675⟩, ⟨9745482,9798711,11407408,11604013,10847239,9244675⟩]
private theorem dw_len_2_23 : dw_2_23.length = 4 := rfl
private theorem f6_ok_2_23 : checkF6List 421 dw_2_23 = true := rfl
private def dw_2_24 : List DelWit6 := [⟨9802835,11640888,11407406,11604012,11305992,9244675⟩, ⟨9802837,11640889,11407409,11604013,11305992,9244675⟩, ⟨9802836,9798713,11407411,11604014,11305992,9244675⟩, ⟨11641463,11640890,11636783,11604015,10854433,9244674⟩]
private theorem dw_len_2_24 : dw_2_24.length = 4 := rfl
private theorem f6_ok_2_24 : checkF6List 425 dw_2_24 = true := rfl
private def dw_2_25 : List DelWit6 := [⟨11641464,11640891,11636784,11604016,10854433,9244674⟩, ⟨11641465,11640892,11636785,11604017,10854433,9244674⟩, ⟨11641466,11640893,11636786,11604015,11313186,9244674⟩, ⟨11641467,11640894,11636787,11604017,11313186,9244674⟩]
private theorem dw_len_2_25 : dw_2_25.length = 4 := rfl
private theorem f6_ok_2_25 : checkF6List 429 dw_2_25 = true := rfl
private def dw_2_26 : List DelWit6 := [⟨11641468,11640895,11407404,11604015,10814983,9244675⟩, ⟨11641469,11640896,11407407,11604016,10814983,9244675⟩, ⟨9741949,11640897,11407410,11604017,10814983,9244675⟩, ⟨11641470,11640898,11407405,11604015,10854433,9244675⟩]
private theorem dw_len_2_26 : dw_2_26.length = 4 := rfl
private theorem f6_ok_2_26 : checkF6List 433 dw_2_26 = true := rfl
private def dw_2_27 : List DelWit6 := [⟨11641471,11640899,11407408,11604016,10854433,9244675⟩, ⟨11641472,11640900,11407406,11604015,11313186,9244675⟩, ⟨11641473,11640901,11407409,11604016,11313186,9244675⟩, ⟨11641474,11640902,11407411,11604017,11313186,9244675⟩]
private theorem dw_len_2_27 : dw_2_27.length = 4 := rfl
private theorem f6_ok_2_27 : checkF6List 437 dw_2_27 = true := rfl
private def dw_2_28 : List DelWit6 := [⟨11641475,11640903,11636786,11604018,11341867,9244674⟩, ⟨11641476,11640904,11636787,11604019,11341867,9244674⟩, ⟨11641477,11640905,11407404,11604018,11044360,9244675⟩, ⟨11641478,11640906,11407410,11604019,11044360,9244675⟩]
private theorem dw_len_2_28 : dw_2_28.length = 4 := rfl
private theorem f6_ok_2_28 : checkF6List 441 dw_2_28 = true := rfl
private def dw_2_29 : List DelWit6 := [⟨11641479,11640907,11407405,11604018,11055138,9244675⟩, ⟨11641480,11640908,11407406,11604018,11341867,9244675⟩, ⟨11641481,11640909,11407411,11604019,11341867,9244675⟩, ⟨3254862,11640910,11407404,11145260,10761219,9244676⟩]
private theorem dw_len_2_29 : dw_2_29.length = 4 := rfl
private theorem f6_ok_2_29 : checkF6List 445 dw_2_29 = true := rfl
private def dw_2_30 : List DelWit6 := [⟨8828021,11640911,11407407,11145263,10761219,9244676⟩, ⟨8828018,11640912,11407410,11145266,10761219,9244676⟩, ⟨9745541,11640913,11407405,11145260,10847239,9244676⟩, ⟨9745542,11640914,11407408,11145263,10847239,9244676⟩]
private theorem dw_len_2_30 : dw_2_30.length = 4 := rfl
private theorem f6_ok_2_30 : checkF6List 449 dw_2_30 = true := rfl
private def dw_2_31 : List DelWit6 := [⟨11641482,11640915,11407406,11145260,11305992,9244676⟩, ⟨11641483,11640916,11407409,11145263,11305992,9244676⟩, ⟨9802891,11640917,11407411,11145266,11305992,9244676⟩, ⟨11641484,11640918,11407405,11145261,10854433,9244676⟩]
private theorem dw_len_2_31 : dw_2_31.length = 4 := rfl
private theorem f6_ok_2_31 : checkF6List 453 dw_2_31 = true := rfl
private def dw_2_32 : List DelWit6 := [⟨11641485,11640919,11407408,11145264,10854433,9244676⟩, ⟨11641486,11640920,11407406,11145261,11313186,9244676⟩, ⟨11641487,11640921,11407409,11145264,11313186,9244676⟩, ⟨11641488,11640922,11407406,11145262,11341867,9244676⟩]
private theorem dw_len_2_32 : dw_2_32.length = 4 := rfl
private theorem f6_ok_2_32 : checkF6List 457 dw_2_32 = true := rfl
private def dw_2_33 : List DelWit6 := [⟨11641489,11640923,11407409,11145265,11341867,9244676⟩, ⟨11641490,11640924,11407411,11145267,11341867,9244676⟩, ⟨3254877,11640925,11636780,11604012,11341868,9244677⟩, ⟨11641491,11640926,11636781,11604013,11341868,9244677⟩]
private theorem dw_len_2_33 : dw_2_33.length = 4 := rfl
private theorem f6_ok_2_33 : checkF6List 461 dw_2_33 = true := rfl
private def dw_2_34 : List DelWit6 := [⟨11641492,11640927,11636782,11604014,11341868,9244677⟩, ⟨11641493,11640928,11636783,11604012,11341869,9244677⟩, ⟨11641494,11640929,11636784,11604013,11341869,9244677⟩, ⟨11641495,11640930,11636785,11604014,11341869,9244677⟩]
private theorem dw_len_2_34 : dw_2_34.length = 4 := rfl
private theorem f6_ok_2_34 : checkF6List 465 dw_2_34 = true := rfl
private def dw_2_35 : List DelWit6 := [⟨11641496,11640931,11636786,11604012,11341870,9244677⟩, ⟨11641497,11640932,11636787,11604014,11341870,9244677⟩, ⟨11641498,11640933,11636780,11604015,11341871,9244677⟩, ⟨11641499,11640934,11636781,11604016,11341871,9244677⟩]
private theorem dw_len_2_35 : dw_2_35.length = 4 := rfl
private theorem f6_ok_2_35 : checkF6List 469 dw_2_35 = true := rfl
private def dw_2_36 : List DelWit6 := [⟨11641500,11640935,11636782,11604017,11341871,9244677⟩, ⟨11641501,11640936,11636783,11604015,11341872,9244677⟩, ⟨11641502,11640937,11636784,11604016,11341872,9244677⟩, ⟨11641503,11640938,11636785,11604017,11341872,9244677⟩]
private theorem dw_len_2_36 : dw_2_36.length = 4 := rfl
private theorem f6_ok_2_36 : checkF6List 473 dw_2_36 = true := rfl
private def dw_2_37 : List DelWit6 := [⟨11641504,11640939,11636786,11604015,11341873,9244677⟩, ⟨11641505,11640940,11636787,11604017,11341873,9244677⟩, ⟨11641506,11640941,11636780,11604018,11341874,9244677⟩, ⟨11641507,11640942,11636782,11604019,11341874,9244677⟩]
private theorem dw_len_2_37 : dw_2_37.length = 4 := rfl
private theorem f6_ok_2_37 : checkF6List 477 dw_2_37 = true := rfl
private def dw_2_38 : List DelWit6 := [⟨11641508,11640943,11636786,11604018,11341875,9244677⟩, ⟨11641509,11640944,11636787,11604019,11341875,9244677⟩, ⟨9806394,11640890,11636788,11604020,11338246,9244678⟩, ⟨9806396,11640891,11636789,11604021,11338246,9244678⟩]
private theorem dw_len_2_38 : dw_2_38.length = 4 := rfl
private theorem f6_ok_2_38 : checkF6List 481 dw_2_38 = true := rfl
private def dw_2_39 : List DelWit6 := [⟨9806402,11640893,11636790,11604020,11338247,9244678⟩, ⟨9806403,11640894,11636791,9765429,11338247,9244678⟩, ⟨9806404,11640900,11636792,11604020,11338247,9244679⟩, ⟨9806406,11640901,11636793,11604021,11338247,9244679⟩]
private theorem dw_len_2_39 : dw_2_39.length = 4 := rfl
private theorem f6_ok_2_39 : checkF6List 485 dw_2_39 = true := rfl
private def dw_2_40 : List DelWit6 := [⟨9806422,11640903,11636790,11604022,11338248,9244678⟩, ⟨9806423,11640904,11636791,11604023,11338248,9244678⟩, ⟨9777739,11640907,9798198,11604022,11108871,9244679⟩, ⟨9806424,11640908,11636792,11604022,11338248,9244679⟩]
private theorem dw_len_2_40 : dw_2_40.length = 4 := rfl
private theorem f6_ok_2_40 : checkF6List 489 dw_2_40 = true := rfl
theorem f6Eval_shard_2 (j : Fin 6583) (hlo : 329 ≤ j.val) (hhi : j.val < 493) :
    ∃ dw, checkDelWit6 (BasisData.getF6 j.val) dw = true ∧
      (evalF6Graph (BasisData.getF6 j.val) dw).checkStrictNeg = true := by
  if hc0 : j.val < 333 then
    exact checkF6List_sound_off f6_ok_2_0 (by omega) (by rw [dw_len_2_0]; omega)
  else
  if hc1 : j.val < 337 then
    exact checkF6List_sound_off f6_ok_2_1 (by omega) (by rw [dw_len_2_1]; omega)
  else
  if hc2 : j.val < 341 then
    exact checkF6List_sound_off f6_ok_2_2 (by omega) (by rw [dw_len_2_2]; omega)
  else
  if hc3 : j.val < 345 then
    exact checkF6List_sound_off f6_ok_2_3 (by omega) (by rw [dw_len_2_3]; omega)
  else
  if hc4 : j.val < 349 then
    exact checkF6List_sound_off f6_ok_2_4 (by omega) (by rw [dw_len_2_4]; omega)
  else
  if hc5 : j.val < 353 then
    exact checkF6List_sound_off f6_ok_2_5 (by omega) (by rw [dw_len_2_5]; omega)
  else
  if hc6 : j.val < 357 then
    exact checkF6List_sound_off f6_ok_2_6 (by omega) (by rw [dw_len_2_6]; omega)
  else
  if hc7 : j.val < 361 then
    exact checkF6List_sound_off f6_ok_2_7 (by omega) (by rw [dw_len_2_7]; omega)
  else
  if hc8 : j.val < 365 then
    exact checkF6List_sound_off f6_ok_2_8 (by omega) (by rw [dw_len_2_8]; omega)
  else
  if hc9 : j.val < 369 then
    exact checkF6List_sound_off f6_ok_2_9 (by omega) (by rw [dw_len_2_9]; omega)
  else
  if hc10 : j.val < 373 then
    exact checkF6List_sound_off f6_ok_2_10 (by omega) (by rw [dw_len_2_10]; omega)
  else
  if hc11 : j.val < 377 then
    exact checkF6List_sound_off f6_ok_2_11 (by omega) (by rw [dw_len_2_11]; omega)
  else
  if hc12 : j.val < 381 then
    exact checkF6List_sound_off f6_ok_2_12 (by omega) (by rw [dw_len_2_12]; omega)
  else
  if hc13 : j.val < 385 then
    exact checkF6List_sound_off f6_ok_2_13 (by omega) (by rw [dw_len_2_13]; omega)
  else
  if hc14 : j.val < 389 then
    exact checkF6List_sound_off f6_ok_2_14 (by omega) (by rw [dw_len_2_14]; omega)
  else
  if hc15 : j.val < 393 then
    exact checkF6List_sound_off f6_ok_2_15 (by omega) (by rw [dw_len_2_15]; omega)
  else
  if hc16 : j.val < 397 then
    exact checkF6List_sound_off f6_ok_2_16 (by omega) (by rw [dw_len_2_16]; omega)
  else
  if hc17 : j.val < 401 then
    exact checkF6List_sound_off f6_ok_2_17 (by omega) (by rw [dw_len_2_17]; omega)
  else
  if hc18 : j.val < 405 then
    exact checkF6List_sound_off f6_ok_2_18 (by omega) (by rw [dw_len_2_18]; omega)
  else
  if hc19 : j.val < 409 then
    exact checkF6List_sound_off f6_ok_2_19 (by omega) (by rw [dw_len_2_19]; omega)
  else
  if hc20 : j.val < 413 then
    exact checkF6List_sound_off f6_ok_2_20 (by omega) (by rw [dw_len_2_20]; omega)
  else
  if hc21 : j.val < 417 then
    exact checkF6List_sound_off f6_ok_2_21 (by omega) (by rw [dw_len_2_21]; omega)
  else
  if hc22 : j.val < 421 then
    exact checkF6List_sound_off f6_ok_2_22 (by omega) (by rw [dw_len_2_22]; omega)
  else
  if hc23 : j.val < 425 then
    exact checkF6List_sound_off f6_ok_2_23 (by omega) (by rw [dw_len_2_23]; omega)
  else
  if hc24 : j.val < 429 then
    exact checkF6List_sound_off f6_ok_2_24 (by omega) (by rw [dw_len_2_24]; omega)
  else
  if hc25 : j.val < 433 then
    exact checkF6List_sound_off f6_ok_2_25 (by omega) (by rw [dw_len_2_25]; omega)
  else
  if hc26 : j.val < 437 then
    exact checkF6List_sound_off f6_ok_2_26 (by omega) (by rw [dw_len_2_26]; omega)
  else
  if hc27 : j.val < 441 then
    exact checkF6List_sound_off f6_ok_2_27 (by omega) (by rw [dw_len_2_27]; omega)
  else
  if hc28 : j.val < 445 then
    exact checkF6List_sound_off f6_ok_2_28 (by omega) (by rw [dw_len_2_28]; omega)
  else
  if hc29 : j.val < 449 then
    exact checkF6List_sound_off f6_ok_2_29 (by omega) (by rw [dw_len_2_29]; omega)
  else
  if hc30 : j.val < 453 then
    exact checkF6List_sound_off f6_ok_2_30 (by omega) (by rw [dw_len_2_30]; omega)
  else
  if hc31 : j.val < 457 then
    exact checkF6List_sound_off f6_ok_2_31 (by omega) (by rw [dw_len_2_31]; omega)
  else
  if hc32 : j.val < 461 then
    exact checkF6List_sound_off f6_ok_2_32 (by omega) (by rw [dw_len_2_32]; omega)
  else
  if hc33 : j.val < 465 then
    exact checkF6List_sound_off f6_ok_2_33 (by omega) (by rw [dw_len_2_33]; omega)
  else
  if hc34 : j.val < 469 then
    exact checkF6List_sound_off f6_ok_2_34 (by omega) (by rw [dw_len_2_34]; omega)
  else
  if hc35 : j.val < 473 then
    exact checkF6List_sound_off f6_ok_2_35 (by omega) (by rw [dw_len_2_35]; omega)
  else
  if hc36 : j.val < 477 then
    exact checkF6List_sound_off f6_ok_2_36 (by omega) (by rw [dw_len_2_36]; omega)
  else
  if hc37 : j.val < 481 then
    exact checkF6List_sound_off f6_ok_2_37 (by omega) (by rw [dw_len_2_37]; omega)
  else
  if hc38 : j.val < 485 then
    exact checkF6List_sound_off f6_ok_2_38 (by omega) (by rw [dw_len_2_38]; omega)
  else
  if hc39 : j.val < 489 then
    exact checkF6List_sound_off f6_ok_2_39 (by omega) (by rw [dw_len_2_39]; omega)
  else
  exact checkF6List_sound_off f6_ok_2_40 (by omega) (by rw [dw_len_2_40]; omega)
end CH96a.CertData
