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

private def dw_0_0 : List DelWit6 := [⟨11641344,11640832,11636736,11603968,11341824,9244672⟩, ⟨11641345,11640833,11636737,11603969,11341824,9244672⟩, ⟨11641346,11640834,11636738,11603969,11341825,9244672⟩, ⟨11641347,11640835,11636739,9768961,11341825,9244672⟩]
private theorem dw_len_0_0 : dw_0_0.length = 4 := rfl
private theorem f6_ok_0_0 : checkF6List 0 dw_0_0 = true := rfl
private def dw_0_1 : List DelWit6 := [⟨11641348,11640836,11636740,9768961,7671809,9244672⟩, ⟨11641349,11640837,11636741,11603969,11341825,9244673⟩, ⟨11641350,11640838,11636738,11603970,11341826,9244672⟩, ⟨11641351,11640839,11636739,11603971,11341826,9244672⟩]
private theorem dw_len_0_1 : dw_0_1.length = 4 := rfl
private theorem f6_ok_0_1 : checkF6List 4 dw_0_1 = true := rfl
private def dw_0_2 : List DelWit6 := [⟨11641352,11640840,11636740,11603971,11341827,9244672⟩, ⟨11641353,11640841,9342977,11145217,11112449,9244673⟩, ⟨11641354,11640842,9801731,11603970,11112449,9244673⟩, ⟨11641355,11640843,7737348,11145217,11341826,9244673⟩]
private theorem dw_len_0_2 : dw_0_2.length = 4 := rfl
private theorem f6_ok_0_2 : checkF6List 8 dw_0_2 = true := rfl
private def dw_0_3 : List DelWit6 := [⟨11641356,11640844,11636741,11603970,11341826,9244673⟩, ⟨11641357,11640845,9801733,11603971,11341826,9244673⟩, ⟨11641358,11640846,7507971,11145217,11341827,9244673⟩, ⟨11641359,11640847,9342981,11603971,11341827,9244673⟩]
private theorem dw_len_0_3 : dw_0_3.length = 4 := rfl
private theorem f6_ok_0_3 : checkF6List 12 dw_0_3 = true := rfl
private def dw_0_4 : List DelWit6 := [⟨11641360,11640848,11636740,11603972,11341828,9244672⟩, ⟨11641361,11640849,7737348,5640193,11112451,9244673⟩, ⟨11641362,11640850,11636741,11145219,11112451,9244673⟩, ⟨11641363,11640851,9801733,11603972,11112451,9244673⟩]
private theorem dw_len_0_4 : dw_0_4.length = 4 := rfl
private theorem f6_ok_0_4 : checkF6List 16 dw_0_4 = true := rfl
private def dw_0_5 : List DelWit6 := [⟨11641364,11640852,9342981,11603972,11341828,9244673⟩, ⟨11641365,11640853,7737348,5640196,11341826,9244674⟩, ⟨11641366,11640854,11636741,11603973,11341826,9244674⟩, ⟨11641367,11640855,7507971,5640196,11341827,9244674⟩]
private theorem dw_len_0_5 : dw_0_5.length = 4 := rfl
private theorem f6_ok_0_5 : checkF6List 20 dw_0_5 = true := rfl
private def dw_0_6 : List DelWit6 := [⟨11641368,11640856,9342981,9768965,11341827,9244674⟩, ⟨11641369,11640857,7737346,5640196,11341827,9244675⟩, ⟨11641370,11640858,7737349,11603973,11341827,9244675⟩, ⟨11641371,11640859,9342981,9080837,11341828,9244674⟩]
private theorem dw_len_0_6 : dw_0_6.length = 4 := rfl
private theorem f6_ok_0_6 : checkF6List 24 dw_0_6 = true := rfl
private def dw_0_7 : List DelWit6 := [⟨11641372,11640860,7737347,5410819,11112451,9244675⟩, ⟨11641373,11640861,7507973,9080837,11341828,9244675⟩, ⟨11641374,11640862,7737349,5640197,11341828,9244676⟩, ⟨11641375,11640863,11636741,11603973,11341829,9244677⟩]
private theorem dw_len_0_7 : dw_0_7.length = 4 := rfl
private theorem f6_ok_0_7 : checkF6List 28 dw_0_7 = true := rfl
private def dw_0_8 : List DelWit6 := [⟨11641376,11640838,11636742,11603974,11341830,9244672⟩, ⟨11641377,11640839,11636743,11603975,11341830,9244672⟩, ⟨11641378,11640840,11636744,11603975,11341831,9244672⟩, ⟨11641379,11640841,11636745,11059202,11055106,9244673⟩]
private theorem dw_len_0_8 : dw_0_8.length = 4 := rfl
private theorem f6_ok_0_8 : checkF6List 32 dw_0_8 = true := rfl
private def dw_0_9 : List DelWit6 := [⟨11641380,11640842,11636746,11603974,11055106,9244673⟩, ⟨11641381,9777162,9744394,11603975,11055106,9244673⟩, ⟨11641382,11640843,11636747,11059202,11341830,9244673⟩, ⟨11641383,11640844,11636748,11603974,11341830,9244673⟩]
private theorem dw_len_0_9 : dw_0_9.length = 4 := rfl
private theorem f6_ok_0_9 : checkF6List 36 dw_0_9 = true := rfl
private def dw_0_10 : List DelWit6 := [⟨11641384,11640845,11636749,11603975,11341830,9244673⟩, ⟨11641385,11640846,11636750,11059202,11341831,9244673⟩, ⟨11641386,11640847,11636751,11603975,11341831,9244673⟩, ⟨11641387,11640848,11636744,11603976,11341832,9244672⟩]
private theorem dw_len_0_10 : dw_0_10.length = 4 := rfl
private theorem f6_ok_0_10 : checkF6List 40 dw_0_10 = true := rfl
private def dw_0_11 : List DelWit6 := [⟨11641388,9089033,11636745,11059203,11055107,9244673⟩, ⟨11641389,9089038,11636746,11145223,11055107,9244673⟩, ⟨11641390,9089035,9744394,11603976,11055107,9244673⟩, ⟨11641391,11640849,11636747,11059203,11112455,9244673⟩]
private theorem dw_len_0_11 : dw_0_11.length = 4 := rfl
private theorem f6_ok_0_11 : checkF6List 44 dw_0_11 = true := rfl
private def dw_0_12 : List DelWit6 := [⟨11641392,11640850,11636748,11145223,11112455,9244673⟩, ⟨11641393,11640851,11636749,11603976,11112455,9244673⟩, ⟨11641394,6995985,11636750,11059203,11341832,9244673⟩, ⟨11641395,11640852,11636751,11603976,11341832,9244673⟩]
private theorem dw_len_0_12 : dw_0_12.length = 4 := rfl
private theorem f6_ok_0_12 : checkF6List 48 dw_0_12 = true := rfl
private def dw_0_13 : List DelWit6 := [⟨11641396,9805835,11636747,11603977,11313154,9244674⟩, ⟨11641397,9805837,11636748,11603978,11313154,9244674⟩, ⟨11641398,9347082,11636750,11603977,11313155,9244674⟩, ⟨11641399,9347084,11636751,9740298,11313155,9244674⟩]
private theorem dw_len_0_13 : dw_0_13.length = 4 := rfl
private theorem f6_ok_0_13 : checkF6List 52 dw_0_13 = true := rfl
private def dw_0_14 : List DelWit6 := [⟨11641400,7426058,7651338,11603977,11313155,9244675⟩, ⟨11641401,9347087,11407373,11603978,11313155,9244675⟩, ⟨11641402,11640853,11636747,11603979,11341830,9244674⟩, ⟨11641403,11640854,11636748,11603980,11341830,9244674⟩]
private theorem dw_len_0_14 : dw_0_14.length = 4 := rfl
private theorem f6_ok_0_14 : checkF6List 56 dw_0_14 = true := rfl
private def dw_0_15 : List DelWit6 := [⟨11641404,9805846,11636749,11603981,11341830,9244674⟩, ⟨11641405,11640855,11636750,11603979,11341831,9244674⟩, ⟨11641406,11640856,11636751,11603981,11341831,9244674⟩, ⟨11641407,9777169,11407369,11603979,11055106,9244675⟩]
private theorem dw_len_0_15 : dw_0_15.length = 4 := rfl
private theorem f6_ok_0_15 : checkF6List 60 dw_0_15 = true := rfl
private def dw_0_16 : List DelWit6 := [⟨11641408,9777171,11407371,11603980,11055106,9244675⟩, ⟨11641409,9777170,11407374,11603981,11055106,9244675⟩, ⟨11641410,9805847,11407370,11603979,11341830,9244675⟩, ⟨11641411,9805848,11407372,11603980,11341830,9244675⟩]
private theorem dw_len_0_16 : dw_0_16.length = 4 := rfl
private theorem f6_ok_0_16 : checkF6List 64 dw_0_16 = true := rfl
private def dw_0_17 : List DelWit6 := [⟨11641412,11640857,7651338,11603979,11341831,9244675⟩, ⟨11641413,11640858,11407373,11603980,11341831,9244675⟩, ⟨11641414,9805850,11407375,11603981,11341831,9244675⟩, ⟨11641415,6967321,11636750,11603982,11341832,9244674⟩]
private theorem dw_len_0_17 : dw_0_17.length = 4 := rfl
private theorem f6_ok_0_17 : checkF6List 68 dw_0_17 = true := rfl
private def dw_0_18 : List DelWit6 := [⟨11641416,11640859,11636751,11603983,11341832,9244674⟩, ⟨11641417,5132302,11407369,11603982,11055107,9244675⟩, ⟨11641418,9089042,11407374,11603983,11055107,9244675⟩, ⟨11641419,11640860,11407370,11603982,11112455,9244675⟩]
private theorem dw_len_0_18 : dw_0_18.length = 4 := rfl
private theorem f6_ok_0_18 : checkF6List 72 dw_0_18 = true := rfl
private def dw_0_19 : List DelWit6 := [⟨11641420,5132311,7651338,11603982,11341832,9244675⟩, ⟨11641421,11640861,11407375,11603983,11341832,9244675⟩, ⟨11641422,9261060,11407369,11145225,10854401,9244676⟩, ⟨11641423,9805840,11407371,11145227,10854401,9244676⟩]
private theorem dw_len_0_19 : dw_0_19.length = 4 := rfl
private theorem f6_ok_0_19 : checkF6List 76 dw_0_19 = true := rfl
private def dw_0_20 : List DelWit6 := [⟨11641424,9261064,11407374,11145230,10854401,9244676⟩, ⟨11641425,6967313,11407370,11145225,11313154,9244676⟩, ⟨11641426,9805844,11407372,11145227,11313154,9244676⟩, ⟨11641427,6967307,7651338,11145225,11313155,9244676⟩]
private theorem dw_len_0_20 : dw_0_20.length = 4 := rfl
private theorem f6_ok_0_20 : checkF6List 80 dw_0_20 = true := rfl
private def dw_0_21 : List DelWit6 := [⟨11641428,9347092,11407373,11145227,11313155,9244676⟩, ⟨11641429,9347091,11407375,11145230,11313155,9244676⟩, ⟨11641430,6995993,11407370,11145226,11341830,9244676⟩, ⟨11641431,9805851,11407372,11145228,11341830,9244676⟩]
private theorem dw_len_0_21 : dw_0_21.length = 4 := rfl
private theorem f6_ok_0_21 : checkF6List 84 dw_0_21 = true := rfl
private def dw_0_22 : List DelWit6 := [⟨11641432,5160983,7651338,11145226,11341831,9244676⟩, ⟨11641433,9805853,11407373,11145228,11341831,9244676⟩, ⟨11641434,6995989,7651338,5554186,11341832,9244676⟩, ⟨11641435,11640862,11407373,11145229,11341832,9244676⟩]
private theorem dw_len_0_22 : dw_0_22.length = 4 := rfl
private theorem f6_ok_0_22 : checkF6List 88 dw_0_22 = true := rfl
private def dw_0_23 : List DelWit6 := [⟨11641436,9805854,11407375,11145231,11341832,9244676⟩, ⟨11641437,9261061,11636745,11603977,11341833,9244677⟩, ⟨11641438,9261074,11636746,11603978,11341833,9244677⟩, ⟨11641439,9261068,9744394,9740298,11341833,9244677⟩]
private theorem dw_len_0_23 : dw_0_23.length = 4 := rfl
private theorem f6_ok_0_23 : checkF6List 92 dw_0_23 = true := rfl
private def dw_0_24 : List DelWit6 := [⟨11641440,7426067,11636747,11603977,11341834,9244677⟩, ⟨11641441,9347098,11636748,11603978,11341834,9244677⟩, ⟨11641442,7512088,11636749,9740298,11341834,9244677⟩, ⟨11641443,7426061,11636750,11603977,7643146,9244677⟩]
private theorem dw_len_0_24 : dw_0_24.length = 4 := rfl
private theorem f6_ok_0_24 : checkF6List 96 dw_0_24 = true := rfl
private def dw_0_25 : List DelWit6 := [⟨11641444,9347094,11636751,9740298,7643146,9244677⟩, ⟨11641445,5361684,11636745,11603979,11341835,9244677⟩, ⟨11641446,5419037,11636746,11603980,11341835,9244677⟩, ⟨11641447,5419035,9744394,11603981,11341835,9244677⟩]
private theorem dw_len_0_25 : dw_0_25.length = 4 := rfl
private theorem f6_ok_0_25 : checkF6List 100 dw_0_25 = true := rfl
private def dw_0_26 : List DelWit6 := [⟨11641448,6995998,11636747,11603979,11341836,9244677⟩, ⟨11641449,11640863,11636748,11603980,11341836,9244677⟩, ⟨11641450,9805855,11636749,11603981,11341836,9244677⟩, ⟨11641451,5132317,11636750,11603979,11341837,9244677⟩]
private theorem dw_len_0_26 : dw_0_26.length = 4 := rfl
private theorem f6_ok_0_26 : checkF6List 104 dw_0_26 = true := rfl
private def dw_0_27 : List DelWit6 := [⟨11641452,9347103,11636751,11603981,11341837,9244677⟩, ⟨11641453,5361679,11636745,11603982,11341838,9244677⟩, ⟨11641454,5361688,9744394,11603983,11341838,9244677⟩, ⟨11641455,6967322,11636750,11603982,11341839,9244677⟩]
private theorem dw_len_0_27 : dw_0_27.length = 4 := rfl
private theorem f6_ok_0_27 : checkF6List 108 dw_0_27 = true := rfl
private def dw_0_28 : List DelWit6 := [⟨11641456,9261087,11636751,11603983,11341839,9244677⟩, ⟨11641457,11640848,11636752,11603984,11341840,9244672⟩, ⟨11641458,11640849,11636753,11059204,11055112,9244673⟩, ⟨11641459,11640850,11636754,11059208,11055112,9244673⟩]
private theorem dw_len_0_28 : dw_0_28.length = 4 := rfl
private theorem f6_ok_0_28 : checkF6List 112 dw_0_28 = true := rfl
private def dw_0_29 : List DelWit6 := [⟨11641460,11640851,11636755,11603984,11055112,9244673⟩, ⟨11641461,6995985,6733841,11059204,11341840,9244673⟩, ⟨11641462,11640852,11636756,11603984,11341840,9244673⟩, ⟨11641463,11640853,11636753,11603985,10854407,9244674⟩]
private theorem dw_len_0_29 : dw_0_29.length = 4 := rfl
private theorem f6_ok_0_29 : checkF6List 116 dw_0_29 = true := rfl
private def dw_0_30 : List DelWit6 := [⟨11641464,11640854,11636754,11603986,10854407,9244674⟩, ⟨11641465,9805846,11636755,11603987,10854407,9244674⟩, ⟨11641466,11640855,6733841,11603985,11313160,9244674⟩, ⟨11641467,11640856,11636756,11603987,11313160,9244674⟩]
private theorem dw_len_0_30 : dw_0_30.length = 4 := rfl
private theorem f6_ok_0_30 : checkF6List 120 dw_0_30 = true := rfl
private def dw_0_31 : List DelWit6 := [⟨11641468,9777169,6733833,11603985,10825731,9244675⟩, ⟨11641469,9777171,11407377,11603986,10825731,9244675⟩, ⟨11641470,9805847,6733838,11603985,10854407,9244675⟩, ⟨11641471,9805848,11407378,11603986,10854407,9244675⟩]
private theorem dw_len_0_31 : dw_0_31.length = 4 := rfl
private theorem f6_ok_0_31 : checkF6List 124 dw_0_31 = true := rfl
private def dw_0_32 : List DelWit6 := [⟨11641472,11640857,6733835,11603985,11313160,9244675⟩, ⟨11641473,11640858,11407379,11603986,11313160,9244675⟩, ⟨11641474,9805850,11407380,11603987,11313160,9244675⟩, ⟨11641475,6967321,6733841,4636689,11341840,9244674⟩]
private theorem dw_len_0_32 : dw_0_32.length = 4 := rfl
private theorem f6_ok_0_32 : checkF6List 128 dw_0_32 = true := rfl
private def dw_0_33 : List DelWit6 := [⟨11641476,11640859,11636756,11603988,11341840,9244674⟩, ⟨11641477,5132302,6733833,4636689,11055108,9244675⟩, ⟨11641478,9089042,8826897,11603988,11055108,9244675⟩, ⟨11641479,11640860,6733838,4636689,11055112,9244675⟩]
private theorem dw_len_0_33 : dw_0_33.length = 4 := rfl
private theorem f6_ok_0_33 : checkF6List 132 dw_0_33 = true := rfl
private def dw_0_34 : List DelWit6 := [⟨11641480,5132311,6733835,4636689,11341840,9244675⟩, ⟨11641481,11640861,11407380,11603988,11341840,9244675⟩, ⟨11641482,6967307,6733835,4636681,11313156,9244676⟩, ⟨11641483,9347092,11407379,11145233,11313156,9244676⟩]
private theorem dw_len_0_34 : dw_0_34.length = 4 := rfl
private theorem f6_ok_0_34 : checkF6List 136 dw_0_34 = true := rfl
private def dw_0_35 : List DelWit6 := [⟨11641484,6995993,6733838,4636686,10854407,9244676⟩, ⟨11641485,9805851,11407378,11145234,10854407,9244676⟩, ⟨11641486,5160983,6733835,4636686,11313160,9244676⟩, ⟨11641487,9805853,11407379,11145234,11313160,9244676⟩]
private theorem dw_len_0_35 : dw_0_35.length = 4 := rfl
private theorem f6_ok_0_35 : checkF6List 140 dw_0_35 = true := rfl
private def dw_0_36 : List DelWit6 := [⟨11641488,6995989,6733835,4636683,11341840,9244676⟩, ⟨11641489,11640862,11407379,11145235,11341840,9244676⟩, ⟨11641490,9805854,11407380,11145236,11341840,9244676⟩, ⟨11641491,9261074,8826894,8822798,6725641,9244677⟩]
private theorem dw_len_0_36 : dw_0_36.length = 4 := rfl
private theorem f6_ok_0_36 : checkF6List 144 dw_0_36 = true := rfl
private def dw_0_37 : List DelWit6 := [⟨11641492,9261068,8826891,8822795,6725641,9244677⟩, ⟨11641493,7426067,11636753,8822793,6725646,9244677⟩, ⟨11641494,9347098,11636754,8822798,6725646,9244677⟩, ⟨11641495,7512088,11636755,8822795,6725646,9244677⟩]
private theorem dw_len_0_37 : dw_0_37.length = 4 := rfl
private theorem f6_ok_0_37 : checkF6List 148 dw_0_37 = true := rfl
private def dw_0_38 : List DelWit6 := [⟨11641496,7426061,6733841,8822793,6725643,9244677⟩, ⟨11641497,9347094,11636756,8822795,6725643,9244677⟩, ⟨11641498,5361684,8826889,11603985,11341841,9244677⟩, ⟨11641499,5419037,8826894,11603986,11341841,9244677⟩]
private theorem dw_len_0_38 : dw_0_38.length = 4 := rfl
private theorem f6_ok_0_38 : checkF6List 152 dw_0_38 = true := rfl
private def dw_0_39 : List DelWit6 := [⟨11641500,5419035,8826891,11603987,11341841,9244677⟩, ⟨11641501,6995998,11636753,11603985,11341842,9244677⟩, ⟨11641502,11640863,11636754,11603986,11341842,9244677⟩, ⟨11641503,9805855,11636755,11603987,11341842,9244677⟩]
private theorem dw_len_0_39 : dw_0_39.length = 4 := rfl
private theorem f6_ok_0_39 : checkF6List 156 dw_0_39 = true := rfl
private def dw_0_40 : List DelWit6 := [⟨11641504,5132317,6733841,11603985,11341843,9244677⟩, ⟨11641505,9347103,11636756,11603987,11341843,9244677⟩, ⟨11641506,5361679,8826889,4636689,4632593,9244677⟩, ⟨11641507,5361688,8826891,11603988,4632593,9244677⟩]
private theorem dw_len_0_40 : dw_0_40.length = 4 := rfl
private theorem f6_ok_0_40 : checkF6List 160 dw_0_40 = true := rfl
theorem f6Eval_shard_0 (j : Fin 6583) (hlo : 0 ≤ j.val) (hhi : j.val < 164) :
    ∃ dw, checkDelWit6 (BasisData.getF6 j.val) dw = true ∧
      (evalF6Graph (BasisData.getF6 j.val) dw).checkStrictNeg = true := by
  if hc0 : j.val < 4 then
    exact checkF6List_sound_off f6_ok_0_0 (by omega) (by rw [dw_len_0_0]; omega)
  else
  if hc1 : j.val < 8 then
    exact checkF6List_sound_off f6_ok_0_1 (by omega) (by rw [dw_len_0_1]; omega)
  else
  if hc2 : j.val < 12 then
    exact checkF6List_sound_off f6_ok_0_2 (by omega) (by rw [dw_len_0_2]; omega)
  else
  if hc3 : j.val < 16 then
    exact checkF6List_sound_off f6_ok_0_3 (by omega) (by rw [dw_len_0_3]; omega)
  else
  if hc4 : j.val < 20 then
    exact checkF6List_sound_off f6_ok_0_4 (by omega) (by rw [dw_len_0_4]; omega)
  else
  if hc5 : j.val < 24 then
    exact checkF6List_sound_off f6_ok_0_5 (by omega) (by rw [dw_len_0_5]; omega)
  else
  if hc6 : j.val < 28 then
    exact checkF6List_sound_off f6_ok_0_6 (by omega) (by rw [dw_len_0_6]; omega)
  else
  if hc7 : j.val < 32 then
    exact checkF6List_sound_off f6_ok_0_7 (by omega) (by rw [dw_len_0_7]; omega)
  else
  if hc8 : j.val < 36 then
    exact checkF6List_sound_off f6_ok_0_8 (by omega) (by rw [dw_len_0_8]; omega)
  else
  if hc9 : j.val < 40 then
    exact checkF6List_sound_off f6_ok_0_9 (by omega) (by rw [dw_len_0_9]; omega)
  else
  if hc10 : j.val < 44 then
    exact checkF6List_sound_off f6_ok_0_10 (by omega) (by rw [dw_len_0_10]; omega)
  else
  if hc11 : j.val < 48 then
    exact checkF6List_sound_off f6_ok_0_11 (by omega) (by rw [dw_len_0_11]; omega)
  else
  if hc12 : j.val < 52 then
    exact checkF6List_sound_off f6_ok_0_12 (by omega) (by rw [dw_len_0_12]; omega)
  else
  if hc13 : j.val < 56 then
    exact checkF6List_sound_off f6_ok_0_13 (by omega) (by rw [dw_len_0_13]; omega)
  else
  if hc14 : j.val < 60 then
    exact checkF6List_sound_off f6_ok_0_14 (by omega) (by rw [dw_len_0_14]; omega)
  else
  if hc15 : j.val < 64 then
    exact checkF6List_sound_off f6_ok_0_15 (by omega) (by rw [dw_len_0_15]; omega)
  else
  if hc16 : j.val < 68 then
    exact checkF6List_sound_off f6_ok_0_16 (by omega) (by rw [dw_len_0_16]; omega)
  else
  if hc17 : j.val < 72 then
    exact checkF6List_sound_off f6_ok_0_17 (by omega) (by rw [dw_len_0_17]; omega)
  else
  if hc18 : j.val < 76 then
    exact checkF6List_sound_off f6_ok_0_18 (by omega) (by rw [dw_len_0_18]; omega)
  else
  if hc19 : j.val < 80 then
    exact checkF6List_sound_off f6_ok_0_19 (by omega) (by rw [dw_len_0_19]; omega)
  else
  if hc20 : j.val < 84 then
    exact checkF6List_sound_off f6_ok_0_20 (by omega) (by rw [dw_len_0_20]; omega)
  else
  if hc21 : j.val < 88 then
    exact checkF6List_sound_off f6_ok_0_21 (by omega) (by rw [dw_len_0_21]; omega)
  else
  if hc22 : j.val < 92 then
    exact checkF6List_sound_off f6_ok_0_22 (by omega) (by rw [dw_len_0_22]; omega)
  else
  if hc23 : j.val < 96 then
    exact checkF6List_sound_off f6_ok_0_23 (by omega) (by rw [dw_len_0_23]; omega)
  else
  if hc24 : j.val < 100 then
    exact checkF6List_sound_off f6_ok_0_24 (by omega) (by rw [dw_len_0_24]; omega)
  else
  if hc25 : j.val < 104 then
    exact checkF6List_sound_off f6_ok_0_25 (by omega) (by rw [dw_len_0_25]; omega)
  else
  if hc26 : j.val < 108 then
    exact checkF6List_sound_off f6_ok_0_26 (by omega) (by rw [dw_len_0_26]; omega)
  else
  if hc27 : j.val < 112 then
    exact checkF6List_sound_off f6_ok_0_27 (by omega) (by rw [dw_len_0_27]; omega)
  else
  if hc28 : j.val < 116 then
    exact checkF6List_sound_off f6_ok_0_28 (by omega) (by rw [dw_len_0_28]; omega)
  else
  if hc29 : j.val < 120 then
    exact checkF6List_sound_off f6_ok_0_29 (by omega) (by rw [dw_len_0_29]; omega)
  else
  if hc30 : j.val < 124 then
    exact checkF6List_sound_off f6_ok_0_30 (by omega) (by rw [dw_len_0_30]; omega)
  else
  if hc31 : j.val < 128 then
    exact checkF6List_sound_off f6_ok_0_31 (by omega) (by rw [dw_len_0_31]; omega)
  else
  if hc32 : j.val < 132 then
    exact checkF6List_sound_off f6_ok_0_32 (by omega) (by rw [dw_len_0_32]; omega)
  else
  if hc33 : j.val < 136 then
    exact checkF6List_sound_off f6_ok_0_33 (by omega) (by rw [dw_len_0_33]; omega)
  else
  if hc34 : j.val < 140 then
    exact checkF6List_sound_off f6_ok_0_34 (by omega) (by rw [dw_len_0_34]; omega)
  else
  if hc35 : j.val < 144 then
    exact checkF6List_sound_off f6_ok_0_35 (by omega) (by rw [dw_len_0_35]; omega)
  else
  if hc36 : j.val < 148 then
    exact checkF6List_sound_off f6_ok_0_36 (by omega) (by rw [dw_len_0_36]; omega)
  else
  if hc37 : j.val < 152 then
    exact checkF6List_sound_off f6_ok_0_37 (by omega) (by rw [dw_len_0_37]; omega)
  else
  if hc38 : j.val < 156 then
    exact checkF6List_sound_off f6_ok_0_38 (by omega) (by rw [dw_len_0_38]; omega)
  else
  if hc39 : j.val < 160 then
    exact checkF6List_sound_off f6_ok_0_39 (by omega) (by rw [dw_len_0_39]; omega)
  else
  exact checkF6List_sound_off f6_ok_0_40 (by omega) (by rw [dw_len_0_40]; omega)
end CH96a.CertData
