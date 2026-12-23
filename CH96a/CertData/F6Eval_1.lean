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

private def dw_1_0 : List DelWit6 := [⟨11641508,6967322,6733841,4636689,11341844,9244677⟩, ⟨11641509,9261087,11636756,11603988,11341844,9244677⟩, ⟨11641510,11640853,11636757,11603989,11341830,9244678⟩, ⟨11641511,11640854,11636758,11603990,11341830,9244678⟩]
private theorem dw_len_1_0 : dw_1_0.length = 4 := rfl
private theorem f6_ok_1_0 : checkF6List 164 dw_1_0 = true := rfl
private def dw_1_1 : List DelWit6 := [⟨11641512,11640855,11636759,11603989,11341831,9244678⟩, ⟨11641513,11640856,11636760,9768982,11341831,9244678⟩, ⟨11641514,11640857,11636761,11603989,11341831,9244679⟩, ⟨11641515,11640858,11636762,11603990,11341831,9244679⟩]
private theorem dw_len_1_1 : dw_1_1.length = 4 := rfl
private theorem f6_ok_1_1 : checkF6List 168 dw_1_1 = true := rfl
private def dw_1_2 : List DelWit6 := [⟨11641516,6967321,11636759,11603991,11341832,9244678⟩, ⟨11641517,11640859,11636760,11603992,11341832,9244678⟩, ⟨11641518,11640860,9801751,11603991,11112455,9244679⟩, ⟨11641519,5132311,11636761,11603991,11341832,9244679⟩]
private theorem dw_len_1_2 : dw_1_2.length = 4 := rfl
private theorem f6_ok_1_2 : checkF6List 172 dw_1_2 = true := rfl
private def dw_1_3 : List DelWit6 := [⟨11641520,11640861,9801754,11603992,11341832,9244679⟩, ⟨11641521,6995989,11636761,11603993,11341832,9244680⟩, ⟨11641522,11640862,11636762,11603994,11341832,9244680⟩, ⟨11641523,11354124,11579404,11575308,11341836,9244681⟩]
private theorem dw_len_1_3 : dw_1_3.length = 4 := rfl
private theorem f6_ok_1_3 : checkF6List 176 dw_1_3 = true := rfl
private def dw_1_4 : List DelWit6 := [⟨11641524,11354130,11579405,11575309,11341836,9244681⟩, ⟨11641525,11354131,11579411,11575309,11341837,9244681⟩, ⟨11641526,7684113,9744395,11575307,11341835,9244682⟩, ⟨11641527,7741463,9744397,11575308,11341835,9244682⟩]
private theorem dw_len_1_4 : dw_1_4.length = 4 := rfl
private theorem f6_ok_1_4 : checkF6List 180 dw_1_4 = true := rfl
private def dw_1_5 : List DelWit6 := [⟨11641528,11411481,9744396,11575309,11341835,9244682⟩, ⟨11641529,7684115,11636757,11575307,11341836,9244682⟩, ⟨11641530,7741464,11636758,11575308,11341836,9244682⟩, ⟨11641531,11411482,9801750,11575309,11341836,9244682⟩]
private theorem dw_len_1_5 : dw_1_5.length = 4 := rfl
private theorem f6_ok_1_5 : checkF6List 184 dw_1_5 = true := rfl
private def dw_1_6 : List DelWit6 := [⟨11641532,7684114,11636759,11575307,11341837,9244682⟩, ⟨11641533,7741466,11636760,11575309,11341837,9244682⟩, ⟨11641534,11354127,11579410,11575314,11341839,9244681⟩, ⟨11641535,11354132,11579411,11575315,11341839,9244681⟩]
private theorem dw_len_1_6 : dw_1_6.length = 4 := rfl
private theorem f6_ok_1_6 : checkF6List 188 dw_1_6 = true := rfl
private def dw_1_7 : List DelWit6 := [⟨11641536,5361678,9744395,11575313,11341838,9244682⟩, ⟨11641537,11411484,9744397,11575314,11341838,9244682⟩, ⟨11641538,5361687,9744396,11575315,11341838,9244682⟩, ⟨11641539,6995986,11636759,11575313,11341839,9244682⟩]
private theorem dw_len_1_7 : dw_1_7.length = 4 := rfl
private theorem f6_ok_1_7 : checkF6List 192 dw_1_7 = true := rfl
private def dw_1_8 : List DelWit6 := [⟨11641540,11411485,11636760,11575315,11341839,9244682⟩, ⟨11641541,6995978,9744401,11575313,11341838,7381002⟩, ⟨11641542,11354135,9744403,11575314,11341838,7381002⟩, ⟨11641543,9031705,9744402,11575315,11341838,7381002⟩]
private theorem dw_len_1_8 : dw_1_8.length = 4 := rfl
private theorem f6_ok_1_8 : checkF6List 196 dw_1_8 = true := rfl
private def dw_1_9 : List DelWit6 := [⟨11641544,6995980,11636761,11575313,11341839,7381002⟩, ⟨11641545,11354136,11636762,11575314,11341839,7381002⟩, ⟨11641546,11411483,9801754,11575315,11341839,7381002⟩, ⟨11641547,5619732,11579403,11603989,11341836,9244683⟩]
private theorem dw_len_1_9 : dw_1_9.length = 4 := rfl
private theorem f6_ok_1_9 : checkF6List 200 dw_1_9 = true := rfl
private def dw_1_10 : List DelWit6 := [⟨11641548,5648411,11579404,11603990,11341836,9244683⟩, ⟨11641549,5648413,11579405,9768982,11341836,9244683⟩, ⟨11641550,5160980,11579409,11603989,11341837,9244683⟩, ⟨11641551,5619741,11579410,11603990,11341837,9244683⟩]
private theorem dw_len_1_10 : dw_1_10.length = 4 := rfl
private theorem f6_ok_1_10 : checkF6List 204 dw_1_10 = true := rfl
private def dw_1_11 : List DelWit6 := [⟨11641552,11153438,11579411,9768982,11341837,9244683⟩, ⟨11641553,6995998,11636757,11603989,11341836,9244684⟩, ⟨11641554,11640863,11636758,11603990,11341836,9244684⟩, ⟨11641555,5132317,11636759,11603989,11341837,9244684⟩]
private theorem dw_len_1_11 : dw_1_11.length = 4 := rfl
private theorem f6_ok_1_11 : checkF6List 208 dw_1_11 = true := rfl
private def dw_1_12 : List DelWit6 := [⟨11641556,9347103,11636760,9768982,11341837,9244684⟩, ⟨11641557,5160987,11636761,11603989,11341837,9244685⟩, ⟨11641558,7741471,11636762,11603990,11341837,9244685⟩, ⟨11641559,5160979,11579409,11603991,11341839,9244683⟩]
private theorem dw_len_1_12 : dw_1_12.length = 4 := rfl
private theorem f6_ok_1_12 : checkF6List 212 dw_1_12 = true := rfl
private def dw_1_13 : List DelWit6 := [⟨11641560,5648414,11579411,11603992,11341839,9244683⟩, ⟨11641561,5361679,9744395,11603991,11341838,9244684⟩, ⟨11641562,5361688,9744396,11603992,11341838,9244684⟩, ⟨11641563,6967322,11636759,11603991,11341839,9244684⟩]
private theorem dw_len_1_13 : dw_1_13.length = 4 := rfl
private theorem f6_ok_1_13 : checkF6List 216 dw_1_13 = true := rfl
private def dw_1_14 : List DelWit6 := [⟨11641564,9261087,11636760,11603992,11341839,9244684⟩, ⟨11641565,5132303,9744401,11603991,11341838,9244685⟩, ⟨11641566,9031706,9744402,11603992,11341838,9244685⟩, ⟨11641567,5132312,11636761,11603991,11341839,9244685⟩]
private theorem dw_len_1_14 : dw_1_14.length = 4 := rfl
private theorem f6_ok_1_14 : checkF6List 220 dw_1_14 = true := rfl
private def dw_1_15 : List DelWit6 := [⟨11641568,7426079,9801754,11603992,11341839,9244685⟩, ⟨11641569,5160973,11579409,11603993,11341839,9244686⟩, ⟨11641570,5619738,11579410,11603994,11341839,9244686⟩, ⟨11641571,11124765,11579411,9768986,11341839,9244686⟩]
private theorem dw_len_1_15 : dw_1_15.length = 4 := rfl
private theorem f6_ok_1_15 : checkF6List 224 dw_1_15 = true := rfl
private def dw_1_16 : List DelWit6 := [⟨11641572,6995990,11636761,11603993,11341839,9244687⟩, ⟨11641573,6995999,11636762,11603994,11341839,9244687⟩, ⟨11641574,6967321,6705177,4608025,11341840,9244678⟩, ⟨11641575,11640859,11636763,11603995,11341840,9244678⟩]
private theorem dw_len_1_16 : dw_1_16.length = 4 := rfl
private theorem f6_ok_1_16 : checkF6List 228 dw_1_16 = true := rfl
private def dw_1_17 : List DelWit6 := [⟨11641576,11640860,11636764,4608025,11055112,9244679⟩, ⟨11641577,5132311,3035159,4608025,11341840,9244679⟩, ⟨11641578,11640861,11636765,11603995,11341840,9244679⟩, ⟨11641579,5160983,3035159,11603996,11313160,9244680⟩]
private theorem dw_len_1_17 : dw_1_17.length = 4 := rfl
private theorem f6_ok_1_17 : checkF6List 232 dw_1_17 = true := rfl
private def dw_1_18 : List DelWit6 := [⟨11641580,6995989,3035159,2773015,11341840,9244680⟩, ⟨11641581,9805854,11636765,11603997,11341840,9244680⟩, ⟨11641582,11354132,11579412,11575316,11341844,9244681⟩, ⟨11641583,5361687,8826892,11575316,4632593,9244682⟩]
private theorem dw_len_1_18 : dw_1_18.length = 4 := rfl
private theorem f6_ok_1_18 : checkF6List 236 dw_1_18 = true := rfl
private def dw_1_19 : List DelWit6 := [⟨11641584,6995986,6705177,2801681,11341844,9244682⟩, ⟨11641585,11411485,11636763,11575316,11341844,9244682⟩, ⟨11641586,5619732,11579406,11575319,11341842,9244683⟩, ⟨11641587,5648413,11579407,11575320,11341842,9244683⟩]
private theorem dw_len_1_19 : dw_1_19.length = 4 := rfl
private theorem f6_ok_1_19 : checkF6List 240 dw_1_19 = true := rfl
private def dw_1_20 : List DelWit6 := [⟨11641588,5160980,3063825,11575319,11341843,9244683⟩, ⟨11641589,11153438,11579412,11575320,11341843,9244683⟩, ⟨11641590,5419035,8826892,11575320,11341841,9244684⟩, ⟨11641591,6995998,11579415,11575319,11341842,9244684⟩]
private theorem dw_len_1_20 : dw_1_20.length = 4 := rfl
private theorem f6_ok_1_20 : checkF6List 244 dw_1_20 = true := rfl
private def dw_1_21 : List DelWit6 := [⟨11641592,9805855,11579416,11575320,11341842,9244684⟩, ⟨11641593,5132317,6705177,11575319,11341843,9244684⟩, ⟨11641594,9347103,11636763,11575320,11341843,9244684⟩, ⟨11641595,5132308,3035150,11575319,11341841,9244685⟩]
private theorem dw_len_1_21 : dw_1_21.length = 4 := rfl
private theorem f6_ok_1_21 : checkF6List 248 dw_1_21 = true := rfl
private def dw_1_22 : List DelWit6 := [⟨11641596,5361693,8826898,11575320,11341841,9244685⟩, ⟨11641597,5160989,11636764,11575319,11341842,9244685⟩, ⟨11641598,5160987,3035159,11575319,11341843,9244685⟩, ⟨11641599,7512095,11636765,11575320,11341843,9244685⟩]
private theorem dw_len_1_22 : dw_1_22.length = 4 := rfl
private theorem f6_ok_1_22 : checkF6List 252 dw_1_22 = true := rfl
private def dw_1_23 : List DelWit6 := [⟨11641600,5160979,3063825,4608025,11341844,9244683⟩, ⟨11641601,5648414,11579412,11603995,11341844,9244683⟩, ⟨11641602,6967322,6705177,4608025,11341844,9244684⟩, ⟨11641603,9261087,11636763,11603995,11341844,9244684⟩]
private theorem dw_len_1_23 : dw_1_23.length = 4 := rfl
private theorem f6_ok_1_23 : checkF6List 256 dw_1_23 = true := rfl
private def dw_1_24 : List DelWit6 := [⟨11641604,9031706,8826898,11603995,4632593,9244685⟩, ⟨11641605,5132312,3035159,4608025,11341844,9244685⟩, ⟨11641606,7426079,11636765,11603995,11341844,9244685⟩, ⟨11641607,5619726,11579406,2773006,6725646,9244686⟩]
private theorem dw_len_1_24 : dw_1_24.length = 4 := rfl
private theorem f6_ok_1_24 : checkF6List 260 dw_1_24 = true := rfl
private def dw_1_25 : List DelWit6 := [⟨11641608,9347100,11579407,8822802,6725646,9244686⟩, ⟨11641609,5160975,3063825,11603996,11341843,9244686⟩, ⟨11641610,6995994,11636764,11603996,11341842,9244687⟩, ⟨11641611,5160984,3035159,11603996,11341843,9244687⟩]
private theorem dw_len_1_25 : dw_1_25.length = 4 := rfl
private theorem f6_ok_1_25 : checkF6List 264 dw_1_25 = true := rfl
private def dw_1_26 : List DelWit6 := [⟨11641612,11124765,11579412,11603997,11341844,9244686⟩, ⟨11641613,5361690,8826898,11603997,4632593,9244687⟩, ⟨11641614,6995990,3035159,2773015,11341844,9244687⟩, ⟨11641615,6967327,11636765,11603997,11341844,9244687⟩]
private theorem dw_len_1_26 : dw_1_26.length = 4 := rfl
private theorem f6_ok_1_26 : checkF6List 268 dw_1_26 = true := rfl
private def dw_1_27 : List DelWit6 := [⟨11641616,6995989,6733845,4636693,11341840,9244688⟩, ⟨11641617,11640862,11636766,11603998,11341840,9244688⟩, ⟨11641618,5619741,10891283,11575322,11341843,9244689⟩, ⟨11641619,11153438,10891284,9740314,11341843,9244689⟩]
private theorem dw_len_1_27 : dw_1_27.length = 4 := rfl
private theorem f6_ok_1_27 : checkF6List 272 dw_1_27 = true := rfl
private def dw_1_28 : List DelWit6 := [⟨11641620,6995998,11579417,11575321,11341842,9244690⟩, ⟨11641621,11640863,11579418,11575322,11341842,9244690⟩, ⟨11641622,5132317,6705175,11575321,11341843,9244690⟩, ⟨11641623,9347103,11579421,9740314,11341843,9244690⟩]
private theorem dw_len_1_28 : dw_1_28.length = 4 := rfl
private theorem f6_ok_1_28 : checkF6List 276 dw_1_28 = true := rfl
private def dw_1_29 : List DelWit6 := [⟨11641624,5160987,6733845,11575321,11341843,9244691⟩, ⟨11641625,7741471,11636766,11575322,11341843,9244691⟩, ⟨11641626,5648414,10891284,11575325,11341844,9244689⟩, ⟨11641627,6967322,6705175,4608023,11341844,9244690⟩]
private theorem dw_len_1_29 : dw_1_29.length = 4 := rfl
private theorem f6_ok_1_29 : checkF6List 280 dw_1_29 = true := rfl
private def dw_1_30 : List DelWit6 := [⟨11641628,9261087,11579421,11575325,11341844,9244690⟩, ⟨11641629,5132312,6733845,4608023,11341844,9244691⟩, ⟨11641630,7426079,9801758,11575325,11341844,9244691⟩, ⟨11641631,6995990,6733845,4636693,11341844,9244692⟩]
private theorem dw_len_1_30 : dw_1_30.length = 4 := rfl
private theorem f6_ok_1_30 : checkF6List 284 dw_1_30 = true := rfl
private def dw_1_31 : List DelWit6 := [⟨11641632,6995999,11636766,11603998,11341844,9244692⟩, ⟨11641633,5648411,3551259,11603990,11341846,9244693⟩, ⟨11641634,5648413,3551261,9768982,11341846,9244693⟩, ⟨11641635,11153438,10891294,9768982,7671830,9244693⟩]
private theorem dw_len_1_31 : dw_1_31.length = 4 := rfl
private theorem f6_ok_1_31 : checkF6List 288 dw_1_31 = true := rfl
private def dw_1_32 : List DelWit6 := [⟨11641636,11640863,11636767,11603990,11341846,9244694⟩, ⟨11641637,5648414,10891294,11603992,11341848,9244693⟩, ⟨11641638,5361688,3321883,11603992,11341847,9244694⟩, ⟨11641639,6967322,3035165,11603991,11341848,9244694⟩]
private theorem dw_len_1_32 : dw_1_32.length = 4 := rfl
private theorem f6_ok_1_32 : checkF6List 292 dw_1_32 = true := rfl
private def dw_1_33 : List DelWit6 := [⟨11641640,9261087,9343007,11603992,11341848,9244694⟩, ⟨11641641,5619738,3522589,11603994,11341848,9244695⟩, ⟨11641642,11124765,10891294,9768986,11341848,9244695⟩, ⟨11641643,6995990,3063835,11603993,11341848,9244696⟩]
private theorem dw_len_1_33 : dw_1_33.length = 4 := rfl
private theorem f6_ok_1_33 : checkF6List 296 dw_1_33 = true := rfl
private def dw_1_34 : List DelWit6 := [⟨11641644,6995999,7737375,11603994,11341848,9244696⟩, ⟨11641645,5648406,3551259,11603994,11341850,9244697⟩, ⟨11641646,11153432,3551261,9768986,11341850,9244697⟩, ⟨11641647,11153435,10891294,9768986,7671834,9244697⟩]
private theorem dw_len_1_34 : dw_1_34.length = 4 := rfl
private theorem f6_ok_1_34 : checkF6List 300 dw_1_34 = true := rfl
private def dw_1_35 : List DelWit6 := [⟨11641648,5648415,11636767,11603994,11341850,9244698⟩, ⟨11641649,5648414,3551262,11603995,11341851,9244693⟩, ⟨11641650,9261087,9228319,11603995,11341851,9244694⟩, ⟨11641651,5160984,3035160,11603996,11313176,9244696⟩]
private theorem dw_len_1_35 : dw_1_35.length = 4 := rfl
private theorem f6_ok_1_35 : checkF6List 304 dw_1_35 = true := rfl
private def dw_1_36 : List DelWit6 := [⟨11641652,11124765,3551262,11603997,11341851,9244695⟩, ⟨11641653,6967327,7393311,11603997,11341851,9244696⟩, ⟨11641654,11153435,3551262,11603997,11341853,9244697⟩, ⟨11641655,5361695,9228319,11603997,11341853,9244698⟩]
private theorem dw_len_1_36 : dw_1_36.length = 4 := rfl
private theorem f6_ok_1_36 : checkF6List 308 dw_1_36 = true := rfl
private def dw_1_37 : List DelWit6 := [⟨11641656,6995999,6733855,11603998,11341851,9244699⟩, ⟨11641657,11153437,10862621,11575325,11341853,9244700⟩, ⟨11641658,5160991,6733855,11603998,11341853,9244701⟩, ⟨11641659,5648415,3551263,11603998,11341854,9244702⟩]
private theorem dw_len_1_37 : dw_1_37.length = 4 := rfl
private theorem f6_ok_1_37 : checkF6List 312 dw_1_37 = true := rfl
private def dw_1_38 : List DelWit6 := [⟨11641660,11640863,11636767,11603999,11341855,9244703⟩, ⟨11641376,11640864,11636768,11604000,11341856,9244672⟩, ⟨11641377,11640865,11636769,11604001,11341856,9244672⟩, ⟨11641378,11640866,11636770,11604001,11341857,9244672⟩]
private theorem dw_len_1_38 : dw_1_38.length = 4 := rfl
private theorem f6_ok_1_38 : checkF6List 316 dw_1_38 = true := rfl
private def dw_1_39 : List DelWit6 := [⟨11641379,11640867,11636771,11044870,11044358,9244673⟩, ⟨11641380,11640868,11636772,11604000,11044358,9244673⟩, ⟨11641381,11640869,11636773,11604001,11044358,9244673⟩, ⟨11641382,11640870,11636774,11044870,11341856,9244673⟩]
private theorem dw_len_1_39 : dw_1_39.length = 4 := rfl
private theorem f6_ok_1_39 : checkF6List 320 dw_1_39 = true := rfl
private def dw_1_40 : List DelWit6 := [⟨11641383,11640871,11636775,11604000,11341856,9244673⟩, ⟨11641384,11640872,11636776,11604001,11341856,9244673⟩, ⟨11641385,11640873,11636777,11044870,11341857,9244673⟩, ⟨11641386,11640874,11636778,11604001,11341857,9244673⟩]
private theorem dw_len_1_40 : dw_1_40.length = 4 := rfl
private theorem f6_ok_1_40 : checkF6List 324 dw_1_40 = true := rfl
private def dw_1_41 : List DelWit6 := [⟨11641387,11640875,11636770,11604002,11341858,9244672⟩]
private theorem dw_len_1_41 : dw_1_41.length = 1 := rfl
private theorem f6_ok_1_41 : checkF6List 328 dw_1_41 = true := rfl
theorem f6Eval_shard_1 (j : Fin 6583) (hlo : 164 ≤ j.val) (hhi : j.val < 329) :
    ∃ dw, checkDelWit6 (BasisData.getF6 j.val) dw = true ∧
      (evalF6Graph (BasisData.getF6 j.val) dw).checkStrictNeg = true := by
  if hc0 : j.val < 168 then
    exact checkF6List_sound_off f6_ok_1_0 (by omega) (by rw [dw_len_1_0]; omega)
  else
  if hc1 : j.val < 172 then
    exact checkF6List_sound_off f6_ok_1_1 (by omega) (by rw [dw_len_1_1]; omega)
  else
  if hc2 : j.val < 176 then
    exact checkF6List_sound_off f6_ok_1_2 (by omega) (by rw [dw_len_1_2]; omega)
  else
  if hc3 : j.val < 180 then
    exact checkF6List_sound_off f6_ok_1_3 (by omega) (by rw [dw_len_1_3]; omega)
  else
  if hc4 : j.val < 184 then
    exact checkF6List_sound_off f6_ok_1_4 (by omega) (by rw [dw_len_1_4]; omega)
  else
  if hc5 : j.val < 188 then
    exact checkF6List_sound_off f6_ok_1_5 (by omega) (by rw [dw_len_1_5]; omega)
  else
  if hc6 : j.val < 192 then
    exact checkF6List_sound_off f6_ok_1_6 (by omega) (by rw [dw_len_1_6]; omega)
  else
  if hc7 : j.val < 196 then
    exact checkF6List_sound_off f6_ok_1_7 (by omega) (by rw [dw_len_1_7]; omega)
  else
  if hc8 : j.val < 200 then
    exact checkF6List_sound_off f6_ok_1_8 (by omega) (by rw [dw_len_1_8]; omega)
  else
  if hc9 : j.val < 204 then
    exact checkF6List_sound_off f6_ok_1_9 (by omega) (by rw [dw_len_1_9]; omega)
  else
  if hc10 : j.val < 208 then
    exact checkF6List_sound_off f6_ok_1_10 (by omega) (by rw [dw_len_1_10]; omega)
  else
  if hc11 : j.val < 212 then
    exact checkF6List_sound_off f6_ok_1_11 (by omega) (by rw [dw_len_1_11]; omega)
  else
  if hc12 : j.val < 216 then
    exact checkF6List_sound_off f6_ok_1_12 (by omega) (by rw [dw_len_1_12]; omega)
  else
  if hc13 : j.val < 220 then
    exact checkF6List_sound_off f6_ok_1_13 (by omega) (by rw [dw_len_1_13]; omega)
  else
  if hc14 : j.val < 224 then
    exact checkF6List_sound_off f6_ok_1_14 (by omega) (by rw [dw_len_1_14]; omega)
  else
  if hc15 : j.val < 228 then
    exact checkF6List_sound_off f6_ok_1_15 (by omega) (by rw [dw_len_1_15]; omega)
  else
  if hc16 : j.val < 232 then
    exact checkF6List_sound_off f6_ok_1_16 (by omega) (by rw [dw_len_1_16]; omega)
  else
  if hc17 : j.val < 236 then
    exact checkF6List_sound_off f6_ok_1_17 (by omega) (by rw [dw_len_1_17]; omega)
  else
  if hc18 : j.val < 240 then
    exact checkF6List_sound_off f6_ok_1_18 (by omega) (by rw [dw_len_1_18]; omega)
  else
  if hc19 : j.val < 244 then
    exact checkF6List_sound_off f6_ok_1_19 (by omega) (by rw [dw_len_1_19]; omega)
  else
  if hc20 : j.val < 248 then
    exact checkF6List_sound_off f6_ok_1_20 (by omega) (by rw [dw_len_1_20]; omega)
  else
  if hc21 : j.val < 252 then
    exact checkF6List_sound_off f6_ok_1_21 (by omega) (by rw [dw_len_1_21]; omega)
  else
  if hc22 : j.val < 256 then
    exact checkF6List_sound_off f6_ok_1_22 (by omega) (by rw [dw_len_1_22]; omega)
  else
  if hc23 : j.val < 260 then
    exact checkF6List_sound_off f6_ok_1_23 (by omega) (by rw [dw_len_1_23]; omega)
  else
  if hc24 : j.val < 264 then
    exact checkF6List_sound_off f6_ok_1_24 (by omega) (by rw [dw_len_1_24]; omega)
  else
  if hc25 : j.val < 268 then
    exact checkF6List_sound_off f6_ok_1_25 (by omega) (by rw [dw_len_1_25]; omega)
  else
  if hc26 : j.val < 272 then
    exact checkF6List_sound_off f6_ok_1_26 (by omega) (by rw [dw_len_1_26]; omega)
  else
  if hc27 : j.val < 276 then
    exact checkF6List_sound_off f6_ok_1_27 (by omega) (by rw [dw_len_1_27]; omega)
  else
  if hc28 : j.val < 280 then
    exact checkF6List_sound_off f6_ok_1_28 (by omega) (by rw [dw_len_1_28]; omega)
  else
  if hc29 : j.val < 284 then
    exact checkF6List_sound_off f6_ok_1_29 (by omega) (by rw [dw_len_1_29]; omega)
  else
  if hc30 : j.val < 288 then
    exact checkF6List_sound_off f6_ok_1_30 (by omega) (by rw [dw_len_1_30]; omega)
  else
  if hc31 : j.val < 292 then
    exact checkF6List_sound_off f6_ok_1_31 (by omega) (by rw [dw_len_1_31]; omega)
  else
  if hc32 : j.val < 296 then
    exact checkF6List_sound_off f6_ok_1_32 (by omega) (by rw [dw_len_1_32]; omega)
  else
  if hc33 : j.val < 300 then
    exact checkF6List_sound_off f6_ok_1_33 (by omega) (by rw [dw_len_1_33]; omega)
  else
  if hc34 : j.val < 304 then
    exact checkF6List_sound_off f6_ok_1_34 (by omega) (by rw [dw_len_1_34]; omega)
  else
  if hc35 : j.val < 308 then
    exact checkF6List_sound_off f6_ok_1_35 (by omega) (by rw [dw_len_1_35]; omega)
  else
  if hc36 : j.val < 312 then
    exact checkF6List_sound_off f6_ok_1_36 (by omega) (by rw [dw_len_1_36]; omega)
  else
  if hc37 : j.val < 316 then
    exact checkF6List_sound_off f6_ok_1_37 (by omega) (by rw [dw_len_1_37]; omega)
  else
  if hc38 : j.val < 320 then
    exact checkF6List_sound_off f6_ok_1_38 (by omega) (by rw [dw_len_1_38]; omega)
  else
  if hc39 : j.val < 324 then
    exact checkF6List_sound_off f6_ok_1_39 (by omega) (by rw [dw_len_1_39]; omega)
  else
  if hc40 : j.val < 328 then
    exact checkF6List_sound_off f6_ok_1_40 (by omega) (by rw [dw_len_1_40]; omega)
  else
  exact checkF6List_sound_off f6_ok_1_41 (by omega) (by rw [dw_len_1_41]; omega)
end CH96a.CertData
