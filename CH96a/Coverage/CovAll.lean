/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import CH96a.BasisData
public import CH96a.BasisF6
public import CH96a.Coverage.CovCore
public import CH96a.Coverage.CovSmall
public import CH96a.Coverage.CovF6_0
public import CH96a.Coverage.CovF6_1
public import CH96a.Coverage.CovF6_2
public import CH96a.Coverage.CovF6_3
public import CH96a.Coverage.CovF6_4
public import CH96a.Coverage.CovF6_5
public import CH96a.Coverage.CovF6_6
public import CH96a.Coverage.CovF6_7
public import CH96a.Coverage.CovF6_8
public import CH96a.Coverage.CovF6_9
public import CH96a.Coverage.CovF6_10
public import CH96a.Coverage.CovF6_11
public import CH96a.Coverage.CovF6_12
public import CH96a.Coverage.CovF6_13
public import CH96a.Coverage.CovF6_14
public import CH96a.Coverage.CovF6_15
public import CH96a.Coverage.CovF6_16
public import CH96a.Coverage.CovF6_17
public import CH96a.Coverage.CovF6_18
public import CH96a.Coverage.CovF6_19

@[expose] public section

namespace CH96a.Coverage

open CH96a.BasisData

/-- Complete coverage theorem for `F₆`: every simple `C₃`-free oriented graph on `Fin 6`
is isomorphic to `getF6 j` for some `j : Fin 6583`. -/
theorem exists_iso_F6 : ∀ R : Fin 6 → Fin 6 → Bool, IsC3Free R →
    ∃ j : Fin 6583, Iso R (fun u v => (getF6 j.val).edge u.val v.val) :=
  coverage_step (k := 5) (M := 317) (N := 6583) (by omega) getF5 getF6 cov_F5 fun i => by
    if hs0 : i.val < 15 then exact covF6_shard_0 i (by omega) hs0 else
    if hs1 : i.val < 31 then exact covF6_shard_1 i (by omega) hs1 else
    if hs2 : i.val < 47 then exact covF6_shard_2 i (by omega) hs2 else
    if hs3 : i.val < 63 then exact covF6_shard_3 i (by omega) hs3 else
    if hs4 : i.val < 79 then exact covF6_shard_4 i (by omega) hs4 else
    if hs5 : i.val < 95 then exact covF6_shard_5 i (by omega) hs5 else
    if hs6 : i.val < 110 then exact covF6_shard_6 i (by omega) hs6 else
    if hs7 : i.val < 126 then exact covF6_shard_7 i (by omega) hs7 else
    if hs8 : i.val < 142 then exact covF6_shard_8 i (by omega) hs8 else
    if hs9 : i.val < 158 then exact covF6_shard_9 i (by omega) hs9 else
    if hs10 : i.val < 174 then exact covF6_shard_10 i (by omega) hs10 else
    if hs11 : i.val < 190 then exact covF6_shard_11 i (by omega) hs11 else
    if hs12 : i.val < 206 then exact covF6_shard_12 i (by omega) hs12 else
    if hs13 : i.val < 221 then exact covF6_shard_13 i (by omega) hs13 else
    if hs14 : i.val < 237 then exact covF6_shard_14 i (by omega) hs14 else
    if hs15 : i.val < 253 then exact covF6_shard_15 i (by omega) hs15 else
    if hs16 : i.val < 269 then exact covF6_shard_16 i (by omega) hs16 else
    if hs17 : i.val < 285 then exact covF6_shard_17 i (by omega) hs17 else
    if hs18 : i.val < 301 then exact covF6_shard_18 i (by omega) hs18 else
    exact covF6_shard_19 i (by omega) i.isLt

end CH96a.Coverage
