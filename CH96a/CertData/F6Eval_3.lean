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

private def dw_3_0 : List DelWit6 := [⟨9806425,11640909,9798201,11604023,11338248,9244679⟩, ⟨9806426,11640922,11636792,11604024,11338248,9244680⟩, ⟨9806428,11640923,11636793,11604025,11338248,9244680⟩, ⟨9247241,11339785,11568649,11568137,11338249,9244681⟩]
private theorem dw_len_3_0 : dw_3_0.length = 4 := rfl
private theorem f6_ok_3_0 : checkF6List 493 dw_3_0 = true := rfl
private def dw_3_1 : List DelWit6 := [⟨9261612,11354147,11568650,11568138,11338249,9244681⟩, ⟨9347640,11354148,11579428,11568138,11338250,9244681⟩, ⟨7509046,11354157,11579429,9704458,11338250,9244681⟩, ⟨9347636,11354158,11579438,9704458,7610890,9244681⟩]
private theorem dw_len_3_1 : dw_3_1.length = 4 := rfl
private theorem f6_ok_3_1 : checkF6List 497 dw_3_1 = true := rfl
private def dw_3_2 : List DelWit6 := [⟨9347641,7734327,11636789,11568138,11338250,9244682⟩, ⟨9089614,11339787,11568649,11575331,11338251,9244681⟩, ⟨9089619,11354150,11568650,11575332,11338251,9244681⟩, ⟨9089617,11354159,9704970,11575333,11338251,9244681⟩]
private theorem dw_len_3_2 : dw_3_2.length = 4 := rfl
private theorem f6_ok_3_2 : checkF6List 501 dw_3_2 = true := rfl
private def dw_3_3 : List DelWit6 := [⟨9806429,11339788,11579427,11575331,11338252,9244681⟩, ⟨9806431,11354151,11579428,11575332,11338252,9244681⟩, ⟨9806430,11354160,11579429,11575333,11338252,9244681⟩, ⟨9347677,11339789,11579436,11575331,11338253,9244681⟩]
private theorem dw_len_3_3 : dw_3_3.length = 4 := rfl
private theorem f6_ok_3_3 : checkF6List 505 dw_3_3 = true := rfl
private def dw_3_4 : List DelWit6 := [⟨9347683,11354152,11579437,11575332,11338253,9244681⟩, ⟨9347680,11354161,11579438,11575333,11338253,9244681⟩, ⟨9032273,11411519,9712163,11575331,11338251,9244682⟩, ⟨9089624,11411522,9712165,11575332,11338251,9244682⟩]
private theorem dw_len_3_4 : dw_3_4.length = 4 := rfl
private theorem f6_ok_3_4 : checkF6List 509 dw_3_4 = true := rfl
private def dw_3_5 : List DelWit6 := [⟨9089622,11411524,9712164,11575333,11338251,9244682⟩, ⟨9806432,11411520,11636788,11575331,11338252,9244682⟩, ⟨9806434,11411523,11636789,11575332,11338252,9244682⟩, ⟨9806433,11411525,9798197,11575333,11338252,9244682⟩]
private theorem dw_len_3_5 : dw_3_5.length = 4 := rfl
private theorem f6_ok_3_5 : checkF6List 513 dw_3_5 = true := rfl
private def dw_3_6 : List DelWit6 := [⟨9347678,11411521,11636790,11575331,11338253,9244682⟩, ⟨9347681,11411526,11636791,11575333,11338253,9244682⟩, ⟨9032275,11354164,9712172,11575331,11338251,7381002⟩, ⟨9089626,11411514,9712174,11575332,11338251,7381002⟩]
private theorem dw_len_3_6 : dw_3_6.length = 4 := rfl
private theorem f6_ok_3_6 : checkF6List 517 dw_3_6 = true := rfl
private def dw_3_7 : List DelWit6 := [⟨9032280,11411517,9712173,11575333,11338251,7381002⟩, ⟨9806435,11354165,9798198,11575331,11338252,7381002⟩, ⟨9806436,11411515,9798199,11575332,11338252,7381002⟩, ⟨9347679,7669813,11636792,11575331,11338253,7381002⟩]
private theorem dw_len_3_7 : dw_3_7.length = 4 := rfl
private theorem f6_ok_3_7 : checkF6List 521 dw_3_7 = true := rfl
private def dw_3_8 : List DelWit6 := [⟨9347684,11411516,11636793,11575332,11338253,7381002⟩, ⟨9347682,11411518,9798201,11575333,11338253,7381002⟩, ⟨5290540,11339790,11568649,11575340,11338254,9244681⟩, ⟨9032265,11354153,11568650,11575341,11338254,9244681⟩]
private theorem dw_len_3_8 : dw_3_8.length = 4 := rfl
private theorem f6_ok_3_8 : checkF6List 525 dw_3_8 = true := rfl
private def dw_3_9 : List DelWit6 := [⟨9032255,11354162,9704970,11575342,11338254,9244681⟩, ⟨9261661,11339791,11579436,11575340,11338255,9244681⟩, ⟨9261677,11354154,11579437,11575341,11338255,9244681⟩, ⟨9261669,11354163,11579438,11575342,11338255,9244681⟩]
private theorem dw_len_3_9 : dw_3_9.length = 4 := rfl
private theorem f6_ok_3_9 : checkF6List 529 dw_3_9 = true := rfl
private def dw_3_10 : List DelWit6 := [⟨5347894,11411529,9712163,11575340,11338254,9244682⟩, ⟨9032267,11411531,9712165,11575341,11338254,9244682⟩, ⟨9032258,11411532,9712164,11575342,11338254,9244682⟩, ⟨9261662,11411530,11636790,11575340,11338255,9244682⟩]
private theorem dw_len_3_10 : dw_3_10.length = 4 := rfl
private theorem f6_ok_3_10 : checkF6List 533 dw_3_10 = true := rfl
private def dw_3_11 : List DelWit6 := [⟨9261670,11411533,11636791,11575342,11338255,9244682⟩, ⟨9032248,11354166,9712172,11575340,11338254,7381002⟩, ⟨9032268,11354173,9712174,11575341,11338254,7381002⟩, ⟨9032260,11411527,9712173,11575342,11338254,7381002⟩]
private theorem dw_len_3_11 : dw_3_11.length = 4 := rfl
private theorem f6_ok_3_11 : checkF6List 537 dw_3_11 = true := rfl
private def dw_3_12 : List DelWit6 := [⟨9261663,11354167,11636792,11575340,11338255,7381002⟩, ⟨9261678,11354174,11636793,11575341,11338255,7381002⟩, ⟨9261671,11411528,9798201,11575342,11338255,7381002⟩, ⟨9089615,11153487,11568649,11604020,11338251,9244683⟩]
private theorem dw_len_3_12 : dw_3_12.length = 4 := rfl
private theorem f6_ok_3_12 : checkF6List 541 dw_3_12 = true := rfl
private def dw_3_13 : List DelWit6 := [⟨9089620,11153490,11568650,11604021,11338251,9244683⟩, ⟨9806437,11124818,11579427,11604020,11338252,9244683⟩, ⟨9806439,11153495,11579428,11604021,11338252,9244683⟩, ⟨9806438,11153497,11579429,9765429,11338252,9244683⟩]
private theorem dw_len_3_13 : dw_3_13.length = 4 := rfl
private theorem f6_ok_3_13 : checkF6List 545 dw_3_13 = true := rfl
private def dw_3_14 : List DelWit6 := [⟨9347685,11124820,11579436,11604020,11338253,9244683⟩, ⟨9347691,11124825,11579437,11604021,11338253,9244683⟩, ⟨9347688,11153499,11579438,9765429,11338253,9244683⟩, ⟨9806440,11640936,11636788,11604020,11338252,9244684⟩]
private theorem dw_len_3_14 : dw_3_14.length = 4 := rfl
private theorem f6_ok_3_14 : checkF6List 549 dw_3_14 = true := rfl
private def dw_3_15 : List DelWit6 := [⟨9806442,11640937,11636789,11604021,11338252,9244684⟩, ⟨9347686,11640939,11636790,11604020,11338253,9244684⟩, ⟨9347689,11640940,11636791,9765429,11338253,9244684⟩, ⟨9347687,11411559,11636792,11604020,11338253,9244685⟩]
private theorem dw_len_3_15 : dw_3_15.length = 4 := rfl
private theorem f6_ok_3_15 : checkF6List 553 dw_3_15 = true := rfl
private def dw_3_16 : List DelWit6 := [⟨9347692,11411562,11636793,11604021,11338253,9244685⟩, ⟨5290542,11153488,11568649,11604022,11338254,9244683⟩, ⟨9032256,11153493,9704970,11604023,11338254,9244683⟩, ⟨9261664,11124821,11579436,11604022,11338255,9244683⟩]
private theorem dw_len_3_16 : dw_3_16.length = 4 := rfl
private theorem f6_ok_3_16 : checkF6List 557 dw_3_16 = true := rfl
private def dw_3_17 : List DelWit6 := [⟨9261672,11153500,11579438,11604023,11338255,9244683⟩, ⟨5347895,11640941,9712163,11604022,11338254,9244684⟩, ⟨9032259,11640942,9712164,11604023,11338254,9244684⟩, ⟨9261665,11640943,11636790,11604022,11338255,9244684⟩]
private theorem dw_len_3_17 : dw_3_17.length = 4 := rfl
private theorem f6_ok_3_17 : checkF6List 561 dw_3_17 = true := rfl
private def dw_3_18 : List DelWit6 := [⟨9261673,11640944,11636791,11604023,11338255,9244684⟩, ⟨9032249,11411565,9712172,11604022,11338254,9244685⟩, ⟨9032261,11411567,9712173,11604023,11338254,9244685⟩, ⟨9261666,11411566,11636792,11604022,11338255,9244685⟩]
private theorem dw_len_3_18 : dw_3_18.length = 4 := rfl
private theorem f6_ok_3_18 : checkF6List 565 dw_3_18 = true := rfl
private def dw_3_19 : List DelWit6 := [⟨9261674,11411568,9798201,11604023,11338255,9244685⟩, ⟨5290541,5519405,11568649,11604024,11338254,9244686⟩, ⟨9032266,11124801,11568650,11604025,11338254,9244686⟩, ⟨9261667,5605433,11579436,11604024,11338255,9244686⟩]
private theorem dw_len_3_19 : dw_3_19.length = 4 := rfl
private theorem f6_ok_3_19 : checkF6List 569 dw_3_19 = true := rfl
private def dw_3_20 : List DelWit6 := [⟨9261679,11124806,11579437,11604025,11338255,9244686⟩, ⟨9261675,11124813,11579438,9765433,11338255,9244686⟩, ⟨9261668,11354212,11636792,11604024,11338255,9244687⟩, ⟨9261680,11354220,11636793,11604025,11338255,9244687⟩]
private theorem dw_len_3_20 : dw_3_20.length = 4 := rfl
private theorem f6_ok_3_20 : checkF6List 573 dw_3_20 = true := rfl
private def dw_3_21 : List DelWit6 := [⟨11641510,11640890,11636794,11604026,11341856,9244678⟩, ⟨11641511,11640891,11636795,11604027,11341856,9244678⟩, ⟨9806503,11640892,11636796,11604028,11341856,9244678⟩, ⟨11641512,11640893,11636797,11604026,11341857,9244678⟩]
private theorem dw_len_3_21 : dw_3_21.length = 4 := rfl
private theorem f6_ok_3_21 : checkF6List 577 dw_3_21 = true := rfl
private def dw_3_22 : List DelWit6 := [⟨11641513,11640894,11636798,11604028,11341857,9244678⟩, ⟨9770615,11640895,11636799,11604026,11044358,9244679⟩, ⟨9770617,11640896,11636800,11604027,11044358,9244679⟩, ⟨9770616,11640897,11636801,11604028,11044358,9244679⟩]
private theorem dw_len_3_22 : dw_3_22.length = 4 := rfl
private theorem f6_ok_3_22 : checkF6List 581 dw_3_22 = true := rfl
private def dw_3_23 : List DelWit6 := [⟨9806504,11640898,11636802,11604026,11341856,9244679⟩, ⟨9806505,11640899,11636803,11604027,11341856,9244679⟩, ⟨11641514,11640900,11636804,11604026,11341857,9244679⟩, ⟨11641515,11640901,11636805,11604027,11341857,9244679⟩]
private theorem dw_len_3_23 : dw_3_23.length = 4 := rfl
private theorem f6_ok_3_23 : checkF6List 585 dw_3_23 = true := rfl
private def dw_3_24 : List DelWit6 := [⟨9806507,11640902,11636806,11604028,11341857,9244679⟩, ⟨11641516,11640903,11636797,11604029,11341858,9244678⟩, ⟨11641517,11640904,11636798,11604030,11341858,9244678⟩, ⟨9770622,11640905,11636799,11604029,11044359,9244679⟩]
private theorem dw_len_3_24 : dw_3_24.length = 4 := rfl
private theorem f6_ok_3_24 : checkF6List 589 dw_3_24 = true := rfl
private def dw_3_25 : List DelWit6 := [⟨9770623,11640906,11636801,11604030,11044359,9244679⟩, ⟨11641518,11640907,11636802,11604029,11112481,9244679⟩, ⟨11641519,11640908,11636804,11604029,11341858,9244679⟩, ⟨11641520,11640909,11636806,11604030,11341858,9244679⟩]
private theorem dw_len_3_25 : dw_3_25.length = 4 := rfl
private theorem f6_ok_3_25 : checkF6List 593 dw_3_25 = true := rfl
private def dw_3_26 : List DelWit6 := [⟨9745522,11640910,11636799,11604031,10761218,9244680⟩, ⟨9745524,11640911,11636800,11604032,10761218,9244680⟩, ⟨9745523,11640912,11636801,11604033,10761218,9244680⟩, ⟨9802874,11640913,11636802,11604031,11305990,9244680⟩]
private theorem dw_len_3_26 : dw_3_26.length = 4 := rfl
private theorem f6_ok_3_26 : checkF6List 597 dw_3_26 = true := rfl
private def dw_3_27 : List DelWit6 := [⟨9802875,11640914,11636803,11604032,11305990,9244680⟩, ⟨9802880,11640915,11636804,11604031,11305991,9244680⟩, ⟨9802882,11640916,11636805,11604032,11305991,9244680⟩, ⟨9802881,11640917,11636806,11604033,11305991,9244680⟩]
private theorem dw_len_3_27 : dw_3_27.length = 4 := rfl
private theorem f6_ok_3_27 : checkF6List 601 dw_3_27 = true := rfl
private def dw_3_28 : List DelWit6 := [⟨9806508,11640918,11636802,11604034,11341856,9244680⟩, ⟨9806509,11640919,11636803,11604035,11341856,9244680⟩, ⟨9806511,11640920,11636804,11604034,11341857,9244680⟩, ⟨9806512,11640921,11636805,11604035,11341857,9244680⟩]
private theorem dw_len_3_28 : dw_3_28.length = 4 := rfl
private theorem f6_ok_3_28 : checkF6List 605 dw_3_28 = true := rfl
private def dw_3_29 : List DelWit6 := [⟨11641521,11640922,11636804,11604036,11341858,9244680⟩, ⟨11641522,11640923,11636805,11604037,11341858,9244680⟩, ⟨9806514,11640924,11636806,11604038,11341858,9244680⟩, ⟨4638346,11339787,11568651,11575334,11341862,9244681⟩]
private theorem dw_len_3_29 : dw_3_29.length = 4 := rfl
private theorem f6_ok_3_29 : checkF6List 609 dw_3_29 = true := rfl
private def dw_3_30 : List DelWit6 := [⟨5641876,11354150,11568652,11575335,11341862,9244681⟩, ⟨5412504,11354159,11568653,11575336,11341862,9244681⟩, ⟨11641523,11354151,11579431,11575335,11341863,9244681⟩, ⟨11641524,11354160,11579432,11575336,11341863,9244681⟩]
private theorem dw_len_3_30 : dw_3_30.length = 4 := rfl
private theorem f6_ok_3_30 : checkF6List 613 dw_3_30 = true := rfl
private def dw_3_31 : List DelWit6 := [⟨11641525,11354161,11579441,11575336,11341864,9244681⟩, ⟨11641526,11411519,11579444,11575334,11341862,9244682⟩, ⟨11641527,11411522,11579445,11575335,11341862,9244682⟩, ⟨11641528,11411524,9733685,11575336,11341862,9244682⟩]
private theorem dw_len_3_31 : dw_3_31.length = 4 := rfl
private theorem f6_ok_3_31 : checkF6List 617 dw_3_31 = true := rfl
private def dw_3_32 : List DelWit6 := [⟨11641529,11411520,11636794,11575334,11341863,9244682⟩, ⟨11641530,11411523,11636795,11575335,11341863,9244682⟩, ⟨11641531,11411525,11636796,11575336,11341863,9244682⟩, ⟨11641532,11411521,11636797,11575334,11341864,9244682⟩]
private theorem dw_len_3_32 : dw_3_32.length = 4 := rfl
private theorem f6_ok_3_32 : checkF6List 621 dw_3_32 = true := rfl
private def dw_3_33 : List DelWit6 := [⟨11641533,11411526,11636798,11575336,11341864,9244682⟩, ⟨2742405,11339790,11568651,11575343,11341865,9244681⟩, ⟨5641875,11354153,11568652,11575344,11341865,9244681⟩, ⟨5412501,11354162,11568653,11575345,11341865,9244681⟩]
private theorem dw_len_3_33 : dw_3_33.length = 4 := rfl
private theorem f6_ok_3_33 : checkF6List 625 dw_3_33 = true := rfl
private def dw_3_34 : List DelWit6 := [⟨2971810,11339791,11579439,11575343,11341866,9244681⟩, ⟨11641534,11354154,11579440,11575344,11341866,9244681⟩, ⟨11641535,11354163,11579441,11575345,11341866,9244681⟩, ⟨11641536,11411529,11579444,11575343,11341865,9244682⟩]
private theorem dw_len_3_34 : dw_3_34.length = 4 := rfl
private theorem f6_ok_3_34 : checkF6List 629 dw_3_34 = true := rfl
private def dw_3_35 : List DelWit6 := [⟨11641537,11411531,11579445,11575344,11341865,9244682⟩, ⟨11641538,11411532,9733685,11575345,11341865,9244682⟩, ⟨11641539,11411530,11636797,11575343,11341866,9244682⟩, ⟨11641540,11411533,11636798,11575345,11341866,9244682⟩]
private theorem dw_len_3_35 : dw_3_35.length = 4 := rfl
private theorem f6_ok_3_35 : checkF6List 633 dw_3_35 = true := rfl
private def dw_3_36 : List DelWit6 := [⟨11641541,11354166,11636799,11575343,11341865,7381002⟩, ⟨11641542,11354173,11636800,11575344,11341865,7381002⟩, ⟨11641543,11411527,11636801,11575345,11341865,7381002⟩, ⟨11641544,11354167,11636804,11575343,11341866,7381002⟩]
private theorem dw_len_3_36 : dw_3_36.length = 4 := rfl
private theorem f6_ok_3_36 : checkF6List 637 dw_3_36 = true := rfl
private def dw_3_37 : List DelWit6 := [⟨11641545,11354174,11636805,11575344,11341866,7381002⟩, ⟨11641546,11411528,11636806,11575345,11341866,7381002⟩, ⟨4609674,11153486,11568651,11575348,11341859,9244683⟩, ⟨5641880,11153489,11568652,11575349,11341859,9244683⟩]
private theorem dw_len_3_37 : dw_3_37.length = 4 := rfl
private theorem f6_ok_3_37 : checkF6List 641 dw_3_37 = true := rfl
private def dw_3_38 : List DelWit6 := [⟨5412500,11153491,11568653,9733173,11341859,9244683⟩, ⟨9806518,11124817,11579430,11575348,11341860,9244683⟩, ⟨9806520,11153494,11579431,11575349,11341860,9244683⟩, ⟨9806519,11153496,11579432,9733173,11341860,9244683⟩]
private theorem dw_len_3_38 : dw_3_38.length = 4 := rfl
private theorem f6_ok_3_38 : checkF6List 645 dw_3_38 = true := rfl
private def dw_3_39 : List DelWit6 := [⟨9344182,11124819,11579439,11575348,11341861,9244683⟩, ⟨9344188,11124824,11579440,11575349,11341861,9244683⟩, ⟨9344185,11153498,11579441,9733173,11341861,9244683⟩, ⟨3254932,11640925,11579444,11575348,11341859,9244684⟩]
private theorem dw_len_3_39 : dw_3_39.length = 4 := rfl
private theorem f6_ok_3_39 : checkF6List 649 dw_3_39 = true := rfl
private def dw_3_40 : List DelWit6 := [⟨9806516,11640926,11579445,11575349,11341859,9244684⟩, ⟨9806515,11640927,9733685,9733173,11341859,9244684⟩, ⟨9806521,11640928,11636794,11575348,11341860,9244684⟩, ⟨9806523,11640929,11636795,11575349,11341860,9244684⟩]
private theorem dw_len_3_40 : dw_3_40.length = 4 := rfl
private theorem f6_ok_3_40 : checkF6List 653 dw_3_40 = true := rfl
private def dw_3_41 : List DelWit6 := [⟨9806522,11640930,11636796,9733173,11341860,9244684⟩]
private theorem dw_len_3_41 : dw_3_41.length = 1 := rfl
private theorem f6_ok_3_41 : checkF6List 657 dw_3_41 = true := rfl
theorem f6Eval_shard_3 (j : Fin 6583) (hlo : 493 ≤ j.val) (hhi : j.val < 658) :
    ∃ dw, checkDelWit6 (BasisData.getF6 j.val) dw = true ∧
      (evalF6Graph (BasisData.getF6 j.val) dw).checkStrictNeg = true := by
  if hc0 : j.val < 497 then
    exact checkF6List_sound_off f6_ok_3_0 (by omega) (by rw [dw_len_3_0]; omega)
  else
  if hc1 : j.val < 501 then
    exact checkF6List_sound_off f6_ok_3_1 (by omega) (by rw [dw_len_3_1]; omega)
  else
  if hc2 : j.val < 505 then
    exact checkF6List_sound_off f6_ok_3_2 (by omega) (by rw [dw_len_3_2]; omega)
  else
  if hc3 : j.val < 509 then
    exact checkF6List_sound_off f6_ok_3_3 (by omega) (by rw [dw_len_3_3]; omega)
  else
  if hc4 : j.val < 513 then
    exact checkF6List_sound_off f6_ok_3_4 (by omega) (by rw [dw_len_3_4]; omega)
  else
  if hc5 : j.val < 517 then
    exact checkF6List_sound_off f6_ok_3_5 (by omega) (by rw [dw_len_3_5]; omega)
  else
  if hc6 : j.val < 521 then
    exact checkF6List_sound_off f6_ok_3_6 (by omega) (by rw [dw_len_3_6]; omega)
  else
  if hc7 : j.val < 525 then
    exact checkF6List_sound_off f6_ok_3_7 (by omega) (by rw [dw_len_3_7]; omega)
  else
  if hc8 : j.val < 529 then
    exact checkF6List_sound_off f6_ok_3_8 (by omega) (by rw [dw_len_3_8]; omega)
  else
  if hc9 : j.val < 533 then
    exact checkF6List_sound_off f6_ok_3_9 (by omega) (by rw [dw_len_3_9]; omega)
  else
  if hc10 : j.val < 537 then
    exact checkF6List_sound_off f6_ok_3_10 (by omega) (by rw [dw_len_3_10]; omega)
  else
  if hc11 : j.val < 541 then
    exact checkF6List_sound_off f6_ok_3_11 (by omega) (by rw [dw_len_3_11]; omega)
  else
  if hc12 : j.val < 545 then
    exact checkF6List_sound_off f6_ok_3_12 (by omega) (by rw [dw_len_3_12]; omega)
  else
  if hc13 : j.val < 549 then
    exact checkF6List_sound_off f6_ok_3_13 (by omega) (by rw [dw_len_3_13]; omega)
  else
  if hc14 : j.val < 553 then
    exact checkF6List_sound_off f6_ok_3_14 (by omega) (by rw [dw_len_3_14]; omega)
  else
  if hc15 : j.val < 557 then
    exact checkF6List_sound_off f6_ok_3_15 (by omega) (by rw [dw_len_3_15]; omega)
  else
  if hc16 : j.val < 561 then
    exact checkF6List_sound_off f6_ok_3_16 (by omega) (by rw [dw_len_3_16]; omega)
  else
  if hc17 : j.val < 565 then
    exact checkF6List_sound_off f6_ok_3_17 (by omega) (by rw [dw_len_3_17]; omega)
  else
  if hc18 : j.val < 569 then
    exact checkF6List_sound_off f6_ok_3_18 (by omega) (by rw [dw_len_3_18]; omega)
  else
  if hc19 : j.val < 573 then
    exact checkF6List_sound_off f6_ok_3_19 (by omega) (by rw [dw_len_3_19]; omega)
  else
  if hc20 : j.val < 577 then
    exact checkF6List_sound_off f6_ok_3_20 (by omega) (by rw [dw_len_3_20]; omega)
  else
  if hc21 : j.val < 581 then
    exact checkF6List_sound_off f6_ok_3_21 (by omega) (by rw [dw_len_3_21]; omega)
  else
  if hc22 : j.val < 585 then
    exact checkF6List_sound_off f6_ok_3_22 (by omega) (by rw [dw_len_3_22]; omega)
  else
  if hc23 : j.val < 589 then
    exact checkF6List_sound_off f6_ok_3_23 (by omega) (by rw [dw_len_3_23]; omega)
  else
  if hc24 : j.val < 593 then
    exact checkF6List_sound_off f6_ok_3_24 (by omega) (by rw [dw_len_3_24]; omega)
  else
  if hc25 : j.val < 597 then
    exact checkF6List_sound_off f6_ok_3_25 (by omega) (by rw [dw_len_3_25]; omega)
  else
  if hc26 : j.val < 601 then
    exact checkF6List_sound_off f6_ok_3_26 (by omega) (by rw [dw_len_3_26]; omega)
  else
  if hc27 : j.val < 605 then
    exact checkF6List_sound_off f6_ok_3_27 (by omega) (by rw [dw_len_3_27]; omega)
  else
  if hc28 : j.val < 609 then
    exact checkF6List_sound_off f6_ok_3_28 (by omega) (by rw [dw_len_3_28]; omega)
  else
  if hc29 : j.val < 613 then
    exact checkF6List_sound_off f6_ok_3_29 (by omega) (by rw [dw_len_3_29]; omega)
  else
  if hc30 : j.val < 617 then
    exact checkF6List_sound_off f6_ok_3_30 (by omega) (by rw [dw_len_3_30]; omega)
  else
  if hc31 : j.val < 621 then
    exact checkF6List_sound_off f6_ok_3_31 (by omega) (by rw [dw_len_3_31]; omega)
  else
  if hc32 : j.val < 625 then
    exact checkF6List_sound_off f6_ok_3_32 (by omega) (by rw [dw_len_3_32]; omega)
  else
  if hc33 : j.val < 629 then
    exact checkF6List_sound_off f6_ok_3_33 (by omega) (by rw [dw_len_3_33]; omega)
  else
  if hc34 : j.val < 633 then
    exact checkF6List_sound_off f6_ok_3_34 (by omega) (by rw [dw_len_3_34]; omega)
  else
  if hc35 : j.val < 637 then
    exact checkF6List_sound_off f6_ok_3_35 (by omega) (by rw [dw_len_3_35]; omega)
  else
  if hc36 : j.val < 641 then
    exact checkF6List_sound_off f6_ok_3_36 (by omega) (by rw [dw_len_3_36]; omega)
  else
  if hc37 : j.val < 645 then
    exact checkF6List_sound_off f6_ok_3_37 (by omega) (by rw [dw_len_3_37]; omega)
  else
  if hc38 : j.val < 649 then
    exact checkF6List_sound_off f6_ok_3_38 (by omega) (by rw [dw_len_3_38]; omega)
  else
  if hc39 : j.val < 653 then
    exact checkF6List_sound_off f6_ok_3_39 (by omega) (by rw [dw_len_3_39]; omega)
  else
  if hc40 : j.val < 657 then
    exact checkF6List_sound_off f6_ok_3_40 (by omega) (by rw [dw_len_3_40]; omega)
  else
  exact checkF6List_sound_off f6_ok_3_41 (by omega) (by rw [dw_len_3_41]; omega)
end CH96a.CertData
