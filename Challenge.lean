/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Set.Card

@[expose] public section

namespace CH96a

/-- Minimum out-degree of a directed relation `E` on `Fin n`. -/
noncomputable def minOutDegree {n : ℕ} (E : Fin n → Fin n → Prop) : ℕ :=
  ⨅ v : Fin n, {w : Fin n | E v w}.ncard

/-- The Caccetta–Häggkvist directed triangle constant `C₉₆`: supremum of
`δ⁺(D) / |V(D)|` over all nonempty finite simple oriented graphs `D` containing no
directed 3-cycle `C₃`. Note that asymmetry `∀ u v, E u v → ¬ E v u` automatically
excludes both loops (`u = v`) and directed 2-cycles, and ensures any `u → v → w → u`
has pairwise distinct vertices. -/
noncomputable def C96 : ℝ :=
  sSup {r : ℝ | ∃ (n : ℕ) (E : Fin n → Fin n → Prop), 0 < n ∧
    (∀ u v, E u v → ¬ E v u) ∧ (¬ ∃ u v w, E u v ∧ E v w ∧ E w u) ∧
    r = (minOutDegree E : ℝ) / (n : ℝ)}

/-- Finite Caccetta–Häggkvist upper threshold: every nonempty finite simple oriented graph
on `n ≥ 1` vertices with every out-degree at least `(16933 / 50000) * n = 0.33866 * n`
contains a directed triangle `C₃`. -/
theorem exists_directed_triangle (n : ℕ) (hn : 0 < n) (E : Fin n → Fin n → Prop)
    (hE : ∀ u v, E u v → ¬ E v u)
    (hdeg : ∀ v, (16933 / 50000 : ℝ) * (n : ℝ) ≤ ({w : Fin n | E v w}.ncard : ℝ)) :
    ∃ u v w, E u v ∧ E v w ∧ E w u := by sorry

/-- Exact rational upper bound `C₉₆ ≤ 16933 / 50000 = 0.33866`. -/
theorem C96_le : C96 ≤ 16933 / 50000 := by sorry

/-- Strict improvement below `0.3387` (and therefore below the prior unstarred `0.3390`). -/
theorem C96_lt_3387 : C96 < 3387 / 10000 := by sorry

/-- Non-vacuity lower bound: `1 / 3 ≤ C₉₆` (via circulant oriented graphs `C_{3r+1}(1..r)`). -/
theorem one_third_le_C96 : 1 / 3 ≤ C96 := by sorry

end CH96a
