/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import CH96a.Defs
import CH96a.Main

@[expose] public section

namespace CH96a

/-- Finite Caccetta–Häggkvist upper threshold: every nonempty finite simple oriented graph
on `n ≥ 1` vertices with every out-degree at least `(16933 / 50000) * n = 0.33866 * n`
contains a directed triangle `C₃`. -/
theorem exists_directed_triangle (n : ℕ) (hn : 0 < n) (E : Fin n → Fin n → Prop)
    (hE : ∀ u v, E u v → ¬ E v u)
    (hdeg : ∀ v, (16933 / 50000 : ℝ) * (n : ℝ) ≤ ({w : Fin n | E v w}.ncard : ℝ)) :
    ∃ u v w, E u v ∧ E v w ∧ E w u :=
  exists_directed_triangle_proof n hn E hE hdeg

/-- Exact rational upper bound `C₉₆ ≤ 16933 / 50000 = 0.33866`. -/
theorem C96_le : C96 ≤ 16933 / 50000 :=
  C96_le_proof

/-- Strict improvement below `0.3387` (and therefore below the prior unstarred `0.3390`). -/
theorem C96_lt_3387 : C96 < 3387 / 10000 :=
  C96_lt_3387_proof

/-- Non-vacuity lower bound: `1 / 3 ≤ C₉₆` (via circulant oriented graphs `C_{3r+1}(1..r)`). -/
theorem one_third_le_C96 : 1 / 3 ≤ C96 :=
  one_third_le_C96_proof

end CH96a
