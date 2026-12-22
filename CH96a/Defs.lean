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

end CH96a
