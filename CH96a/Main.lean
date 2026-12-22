/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import CH96a.MainCore
public import CH96a.CertData.F6EvalAll
import Mathlib.Tactic.NormNum

@[expose] public section

namespace CH96a

/-- Complete machine-checked proof of the finite Caccetta–Häggkvist threshold
`16933 / 50000 = 0.33866`. -/
theorem exists_directed_triangle_proof (n : ℕ) (hn : 0 < n) (E : Fin n → Fin n → Prop)
    (hE : ∀ u v, E u v → ¬ E v u)
    (hdeg : ∀ v, (16933 / 50000 : ℝ) * (n : ℝ) ≤ ({w : Fin n | E v w}.ncard : ℝ)) :
    ∃ u v w, E u v ∧ E v w ∧ E w u :=
  exists_directed_triangle_of_F6_cert CertData.all_F6_strict_neg n hn E hE hdeg

/-- Exact rational upper bound `C₉₆ ≤ 16933 / 50000 = 0.33866`. -/
theorem C96_le_proof : C96 ≤ 16933 / 50000 :=
  C96_le_of_finite exists_directed_triangle_proof

/-- Strict improvement below `0.3387` (and therefore below the prior unstarred `0.3390`). -/
theorem C96_lt_3387_proof : C96 < 3387 / 10000 :=
  lt_of_le_of_lt C96_le_proof (by norm_num)

end CH96a
