/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Original Lean 4 formalization code and newly synthesized certificate entries are
released under the MIT license (see LICENSE). Adapted order-6 basis graph indexing
and flag-algebra certificate structures/tables from Chucheng Xiang ([Xia2026b])
are subject to CC-BY-4.0 attribution terms (see THIRD_PARTY_NOTICES.md and ATTRIBUTION.md).
-/
module

public import CH96a.CertData.F6Eval_0
public import CH96a.CertData.F6Eval_1
public import CH96a.CertData.F6Eval_2
public import CH96a.CertData.F6Eval_3
public import CH96a.CertData.F6Eval_4
public import CH96a.CertData.F6Eval_5
public import CH96a.CertData.F6Eval_6
public import CH96a.CertData.F6Eval_7
public import CH96a.CertData.F6Eval_8
public import CH96a.CertData.F6Eval_9
public import CH96a.CertData.F6Eval_10
public import CH96a.CertData.F6Eval_11
public import CH96a.CertData.F6Eval_12
public import CH96a.CertData.F6Eval_13
public import CH96a.CertData.F6Eval_14
public import CH96a.CertData.F6Eval_15
public import CH96a.CertData.F6Eval_16
public import CH96a.CertData.F6Eval_17
public import CH96a.CertData.F6Eval_18
public import CH96a.CertData.F6Eval_19
public import CH96a.CertData.F6Eval_20
public import CH96a.CertData.F6Eval_21
public import CH96a.CertData.F6Eval_22
public import CH96a.CertData.F6Eval_23
public import CH96a.CertData.F6Eval_24
public import CH96a.CertData.F6Eval_25
public import CH96a.CertData.F6Eval_26
public import CH96a.CertData.F6Eval_27
public import CH96a.CertData.F6Eval_28
public import CH96a.CertData.F6Eval_29
public import CH96a.CertData.F6Eval_30
public import CH96a.CertData.F6Eval_31
public import CH96a.CertData.F6Eval_32
public import CH96a.CertData.F6Eval_33
public import CH96a.CertData.F6Eval_34
public import CH96a.CertData.F6Eval_35
public import CH96a.CertData.F6Eval_36
public import CH96a.CertData.F6Eval_37
public import CH96a.CertData.F6Eval_38
public import CH96a.CertData.F6Eval_39

@[expose] public section

namespace CH96a.CertData

/-- All `6,583` `F_6` basis graphs carry valid `F_5` vertex-deletion witnesses and satisfy the strict
negative certificate inequality `50000 * A + 16933 * B < 0 ∧ B < 0`. -/
theorem all_F6_strict_neg (j : Fin 6583) :
    ∃ dw, checkDelWit6 (BasisData.getF6 j.val) dw = true ∧
      (evalF6Graph (BasisData.getF6 j.val) dw).checkStrictNeg = true := by
  if hs0 : j.val < 164 then exact f6Eval_shard_0 j (by omega) hs0 else
  if hs1 : j.val < 329 then exact f6Eval_shard_1 j (by omega) hs1 else
  if hs2 : j.val < 493 then exact f6Eval_shard_2 j (by omega) hs2 else
  if hs3 : j.val < 658 then exact f6Eval_shard_3 j (by omega) hs3 else
  if hs4 : j.val < 822 then exact f6Eval_shard_4 j (by omega) hs4 else
  if hs5 : j.val < 987 then exact f6Eval_shard_5 j (by omega) hs5 else
  if hs6 : j.val < 1152 then exact f6Eval_shard_6 j (by omega) hs6 else
  if hs7 : j.val < 1316 then exact f6Eval_shard_7 j (by omega) hs7 else
  if hs8 : j.val < 1481 then exact f6Eval_shard_8 j (by omega) hs8 else
  if hs9 : j.val < 1645 then exact f6Eval_shard_9 j (by omega) hs9 else
  if hs10 : j.val < 1810 then exact f6Eval_shard_10 j (by omega) hs10 else
  if hs11 : j.val < 1974 then exact f6Eval_shard_11 j (by omega) hs11 else
  if hs12 : j.val < 2139 then exact f6Eval_shard_12 j (by omega) hs12 else
  if hs13 : j.val < 2304 then exact f6Eval_shard_13 j (by omega) hs13 else
  if hs14 : j.val < 2468 then exact f6Eval_shard_14 j (by omega) hs14 else
  if hs15 : j.val < 2633 then exact f6Eval_shard_15 j (by omega) hs15 else
  if hs16 : j.val < 2797 then exact f6Eval_shard_16 j (by omega) hs16 else
  if hs17 : j.val < 2962 then exact f6Eval_shard_17 j (by omega) hs17 else
  if hs18 : j.val < 3126 then exact f6Eval_shard_18 j (by omega) hs18 else
  if hs19 : j.val < 3291 then exact f6Eval_shard_19 j (by omega) hs19 else
  if hs20 : j.val < 3456 then exact f6Eval_shard_20 j (by omega) hs20 else
  if hs21 : j.val < 3620 then exact f6Eval_shard_21 j (by omega) hs21 else
  if hs22 : j.val < 3785 then exact f6Eval_shard_22 j (by omega) hs22 else
  if hs23 : j.val < 3949 then exact f6Eval_shard_23 j (by omega) hs23 else
  if hs24 : j.val < 4114 then exact f6Eval_shard_24 j (by omega) hs24 else
  if hs25 : j.val < 4278 then exact f6Eval_shard_25 j (by omega) hs25 else
  if hs26 : j.val < 4443 then exact f6Eval_shard_26 j (by omega) hs26 else
  if hs27 : j.val < 4608 then exact f6Eval_shard_27 j (by omega) hs27 else
  if hs28 : j.val < 4772 then exact f6Eval_shard_28 j (by omega) hs28 else
  if hs29 : j.val < 4937 then exact f6Eval_shard_29 j (by omega) hs29 else
  if hs30 : j.val < 5101 then exact f6Eval_shard_30 j (by omega) hs30 else
  if hs31 : j.val < 5266 then exact f6Eval_shard_31 j (by omega) hs31 else
  if hs32 : j.val < 5430 then exact f6Eval_shard_32 j (by omega) hs32 else
  if hs33 : j.val < 5595 then exact f6Eval_shard_33 j (by omega) hs33 else
  if hs34 : j.val < 5760 then exact f6Eval_shard_34 j (by omega) hs34 else
  if hs35 : j.val < 5924 then exact f6Eval_shard_35 j (by omega) hs35 else
  if hs36 : j.val < 6089 then exact f6Eval_shard_36 j (by omega) hs36 else
  if hs37 : j.val < 6253 then exact f6Eval_shard_37 j (by omega) hs37 else
  if hs38 : j.val < 6418 then exact f6Eval_shard_38 j (by omega) hs38 else
  exact f6Eval_shard_39 j (by omega) j.isLt

end CH96a.CertData
